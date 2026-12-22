/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic

/-!
# Locating common error rows from an interleaved syndrome

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Construction 5.14 and Proposition 5.15, pp. 139–140.
Vadhan gives ordinary full-field Reed–Solomon evaluation and its degree-based relative distance.
The column-span decoder for shared errors and its hypotheses are local results. -/

@[expose] public section

namespace Cslib.CodingTheory.InterleavedSyndrome

open Module Finset Matrix LinearCode
variable {F I J : Type*} [Field F] {r : ℕ}

/-- **Full-spark parity columns.**
For a matrix with $r$ check rows over a field and coordinate index $I$, every family of
at most $r$ distinct indexed columns must be linearly independent. This is a property of
the check matrix, not of the received streams.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.3, Proposition 5.15(2), p. 140;
the source's ordinary evaluation distance motivates the distinct-site setting. This matrix
hypothesis is used for interleaved location here. -/
def FullSpark (H : Matrix (Fin r) I F) := ∀ S : Finset I, S.card ≤ r → LinearIndepOn F H.col S

/-- **Power-check matrix at arbitrary field sites.**
For field-valued sites $a_i$ and $r$ parity rows, column $i$ contains powers zero through
$r-1$ of $a_i$, starting with one when $r>0$. Stored words will be in the kernel of this
matrix; no assumption on the site multipliers of an evaluation encoder is implicit.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.3, Construction 5.14, p. 139;
powers at sites come from polynomial evaluation. Their use as columns of this parity matrix is a
local construction. -/
def powerCheck (a : I → F) (r : ℕ) : Matrix (Fin r) I F := of fun j i ↦ a i ^ j.val

/-- **Vandermonde checks have the required independence.**
For any field, any injective site map and any number of rows, every restriction to $t\le r$
coordinates is independent. Its first $t$ rows give a square transposed Vandermonde
system; distinct site values make its determinant nonzero. The field need not be finite.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.3, Construction 5.14 and Proposition 5.15(2), pp. 139–140;
full spark at arbitrary distinct sites is verified here, not attributed to the ordinary full-field
distance statement. -/
theorem vandermonde_spark (a : I → F) (ha : Function.Injective a) (r : ℕ) :
    FullSpark (powerCheck a r) := by
  classical
  intro S small; apply Fintype.linearIndependent_iff.mpr; intro g eq j
  let e : Fin S.card ≃ S := (equivFinOfCardEq rfl).symm
  let α (z : Fin S.card) := a (e z).val
  have inj : Function.Injective α := ha.comp (Subtype.val_injective.comp e.injective)
  have vanish := eq_zero_of_forall_pow_sum_mul_pow_eq_zero (v := fun z ↦ g (e z)) inj (fun i ↦ by
    have h := congrFun eq (i.castLE small)
    rw [e.sum_comp (fun z : S ↦ g z * a z.val ^ i.val)]
    simpa [powerCheck, Matrix.col, Function.swap, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] using h)
  simpa using congrFun vanish (e.symm j)

private abbrev cols (H : Matrix (Fin r) I F) (S : Finset I) := H.submatrix id (fun i : S ↦ i.val)
private abbrev rows (M : Matrix I J F) (S : Finset I) := M.submatrix (fun i : S ↦ i.val) id
private lemma col_range (H : Matrix (Fin r) I F) (S : Finset I) :
    (cols H S).mulVecLin.range = Submodule.span F (H.col '' (S : Set I)) := by
  rw [range_mulVecLin, Set.image_eq_range]; rfl
private lemma inject (H : Matrix (Fin r) I F) (hs : FullSpark H) {S : Finset I}
    (small : S.card ≤ r) :
    Function.Injective (cols H S).mulVec := mulVec_injective_iff.mpr (hs S small)

variable [Fintype I] [Fintype J]

/-- **Column-space locator.**
For finite coordinate and stream sets, multiply the received matrix $Y$ by the check
matrix $H$. Return precisely the coordinate indices whose check columns lie in the
image of the resulting syndrome as a linear map. No error set or error count is supplied.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.3, Construction 5.14 and Proposition 5.15(2), pp. 139–140;
this interleaved syndrome test is derived here, not the source's evaluation-code decoder. -/
noncomputable def locate (H : Matrix (Fin r) I F) (Y : Matrix I J F) : Finset I := by
  classical exact univ.filter fun i ↦ H.col i ∈ (H * Y).mulVecLin.range

omit [Fintype J] in
/-- **Parity-kernel streams are exactly zero matrix syndrome.**
For finite coordinates $I$ and an arbitrary stream index set $J$, a stored matrix belongs
stream by stream to the given parity-check kernel exactly when multiplying the whole matrix
by $H$ gives zero.
No full-spark or independence assumption is needed for this identification.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.3, Construction 5.14, p. 139;
here the stored code is defined through the merged parity kernel rather than assuming an
unweighted evaluation presentation. -/
theorem streams (H : Matrix (Fin r) I F) (C : Matrix I J F) :
    (∀ j, C.col j ∈ ofParityCheck H) ↔ H * C = 0 := by
  constructor
  · intro h; ext i j; exact congrFun (mem_ofParityCheck.mp (h j)) i
  · intro h j; apply mem_ofParityCheck.mpr; funext i; exact congrFun (congrFun h i) j

omit [Fintype J] in
private lemma restrict_mul (H : Matrix (Fin r) I F) (M : Matrix I J F) (S : Finset I)
    (off : ∀ i ∉ S, M i = 0) : H * M = cols H S * rows M S := by
  apply Matrix.ext; intro j k
  change (∑ i, H j i * M i k) = ∑ i : S, H j i.val * M i.val k
  rw [← S.sum_subtype (fun _ ↦ Iff.rfl) (fun i ↦ H j i * M i k)]; symm
  exact sum_subset (subset_univ S) (fun i _ hi ↦ by simp [off i hi])

/-- **Syndrome factorization, span inclusion and rank.**
Over a field $F$, suppose the received matrix is $C+M$, with all stored streams in the parity
kernel and $M$ zero outside $S$. For full-spark $H$ and $|S|\le r$, the syndrome factors through
those check columns, has column space contained in their span, and has rank exactly the rank of
the error matrix restricted to $S$. No independence of the error rows is used yet.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.3, Proposition 5.15(2), p. 140; the interleaved syndrome factorization and rank identification are local results for a parity-check kernel. -/
theorem factor (H : Matrix (Fin r) I F) (hs : FullSpark H) (C M : Matrix I J F) (S : Finset I)
    (small : S.card ≤ r) (valid : ∀ j, C.col j ∈ ofParityCheck H) (off : ∀ i ∉ S, M i = 0) :
    let A := H.submatrix id (fun i : S ↦ i.val); let B := M.submatrix (fun i : S ↦ i.val) id
    let Z := H * (C + M)
    Z = A * B ∧ Z.mulVecLin.range ≤ Submodule.span F (H.col '' (S : Set I)) ∧ Z.rank = B.rank := by
  intro A B Z; have eq : Z = A * B := by
    dsimp [Z]; rw [Matrix.mul_add, (streams H C).mp valid, zero_add, restrict_mul H M S off]
  have inc : Function.Injective A.mulVecLin := inject H hs small
  rw [eq, mulVecLin_mul, LinearMap.range_comp, ← col_range]
  refine ⟨rfl, fun _ ⟨x, _, e⟩ ↦ ⟨x, e⟩, ?_⟩
  change finrank F (A * B).mulVecLin.range = _; rw [mulVecLin_mul, LinearMap.range_comp]
  exact (B.mulVecLin.range.equivMapOfInjective A.mulVecLin inc).finrank_eq.symm

/-- **Exact error localization and its rank requirement.**
On finite coordinates and streams over a field, let the error matrix be supported on $S$
with $|S|<r$ and all transmitted streams in the check kernel of $H$.
Assume $H$ is full spark: every family of at most $r$ of its columns is linearly independent;
since $|S|<r$, each column outside $S$ is then independent of the columns indexed by $S$.
No index outside $S$ is selected. The syndrome spans the check columns indexed by $S$,
equivalently the locator returns *all* of $S$, exactly when the restricted error rows have
rank $|S|$. This needs one extra independent check column for excluding a false positive,
hence the strict cutoff.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.3, Construction 5.14, p. 139 and Proposition 5.15(2), p. 140; exact recovery from the syndrome span and the row-rank criterion are derived here. -/
theorem localization (H : Matrix (Fin r) I F) (hs : FullSpark H) (C M : Matrix I J F) (S : Finset I)
    (small : S.card < r) (valid : ∀ j, C.col j ∈ ofParityCheck H) (off : ∀ i ∉ S, M i = 0) :
    let Z := H * (C + M); let U := Submodule.span F (H.col '' (S : Set I))
    let B := M.submatrix (fun i : S ↦ i.val) id; let L := locate H (C + M)
    L ⊆ S ∧ (Z.mulVecLin.range = U ↔ B.rank = S.card) ∧ (L = S ↔ B.rank = S.card) := by
  classical
  intro Z U B L; obtain ⟨_, sub, rank⟩ := factor H hs C M S small.le valid off
  have dim : finrank F U = S.card := by
    rw [show U = (cols H S).mulVecLin.range from (col_range ..).symm]
    simpa using LinearMap.finrank_range_of_inj
      (show Function.Injective (cols H S).mulVecLin from inject H hs small.le)
  have spanEq : Z.mulVecLin.range = U ↔ B.rank = S.card := by
    change finrank F Z.mulVecLin.range = B.rank at rank
    exact ⟨fun eq ↦ rank.symm.trans ((congrArg (fun P : Submodule F _ ↦ finrank F P) eq).trans dim),
      fun eq ↦ Submodule.eq_of_le_of_finrank_le sub (by rw [dim, rank, eq])⟩
  have outside : L ⊆ S := by
    intro i hi; by_contra out
    have big := hs (insert i S) (by rw [card_insert_of_notMem out]; omega)
    rw [coe_insert] at big
    exact big.notMem_span_of_insert out (sub (mem_filter.mp hi).2)
  refine ⟨outside, spanEq, ?_⟩; rw [← spanEq]; constructor
  · intro eq; apply le_antisymm sub; apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩; exact (mem_filter.mp (eq ▸ hi : i ∈ L)).2
  · intro eq; apply Subset.antisymm outside; intro i hi; apply mem_filter.mpr
    exact ⟨mem_univ _, eq ▸ Submodule.subset_span ⟨i, hi, rfl⟩⟩

omit [Fintype I] in
/-- **Full rank really is independence across streams.**
For a matrix with finitely many stream columns over a field, restricting to $S$ yields
rank $|S|$ iff the indexed error rows are independent as vectors of stream values. Then
there are at least $|S|$ streams, and each designated error row is actually nonzero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.3, Proposition 5.15, p. 140; this identifies the row-diversity hypothesis for the local interleaved argument, not a condition in the source. -/
theorem row_rank (M : Matrix I J F) (S : Finset I) : let B := M.submatrix (fun i : S ↦ i.val) id
    (B.rank = S.card ↔ LinearIndependent F (fun i : S ↦ M i.val)) ∧
    (B.rank = S.card → S.card ≤ Fintype.card J ∧ ∀ i ∈ S, M i ≠ 0) := by
  intro B; have iff : B.rank = S.card ↔ LinearIndependent F (fun i : S ↦ M i.val) := by
    rw [← rank_transpose B, rank_eq_finrank_span_cols, linearIndependent_iff_card_eq_finrank_span,
      Fintype.card_coe]
    exact eq_comm
  refine ⟨iff, fun h ↦ ⟨h ▸ B.rank_le_card_width, ?_⟩⟩
  intro i hi; exact (iff.mp h).ne_zero ⟨i, hi⟩

/-- **Error values from the received matrix alone.**
Locate the support using the syndrome span. For each stream take a preimage of its
syndrome under the matrix restricted to the located columns and pad by zeros off the
located set. This is a choice-based specification of linear solving, not a running-time
claim or a guarantee outside the rank and support-size hypotheses.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.3, Construction 5.14, p. 139; the syndrome-only error estimate for several streams is constructed here. -/
noncomputable def correction (H : Matrix (Fin r) I F) (Y : Matrix I J F) : Matrix I J F := by
  classical
  let A := H.submatrix id (fun z : locate H Y ↦ z.val)
  exact of fun i j ↦
    if hi : i ∈ locate H Y then Function.invFun A.mulVec ((H * Y).col j) ⟨i, hi⟩ else 0

/-- **The shared locations, every error value, and the transmitted streams are recovered.**
Over a field $F$, for finite coordinates and streams, assume full-spark parity columns, valid
stored streams, and arbitrary errors supported on $S$ with $|S|<r$. If their restricted row rank
is $|S|$, the received data determine $S$, the whole error matrix and the original matrix, even
if some of those rows are silent in individual streams. This gives uniqueness among
decompositions satisfying the stated hypotheses, not unique decoding at that radius against every
adversarial error pattern.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.3, Construction 5.14 and Proposition 5.15(2), pp. 139–140;
this collaborative exact reconstruction is proved here for a parity kernel rather than attributed
to the ordinary Reed–Solomon statement. -/
theorem recover (H : Matrix (Fin r) I F) (hs : FullSpark H) (C M : Matrix I J F) (S : Finset I)
    (small : S.card < r) (valid : ∀ j, C.col j ∈ ofParityCheck H) (off : ∀ i ∉ S, M i = 0)
    (rank : (M.submatrix (fun i : S ↦ i.val) id).rank = S.card) :
    let Y := C + M; locate H Y = S ∧ correction H Y = M ∧ Y - correction H Y = C := by
  classical
  intro Y; have loc : locate H Y = S := ((localization H hs C M S small valid off).2.2).mpr rank
  have fac := (factor H hs C M S small.le valid off).1
  have exactVal : correction H Y = M := by
    apply Matrix.ext; intro i j; unfold correction; simp only [of_apply]; subst S
    split_ifs with hi
    · let A := cols H (locate H Y); let u (p : locate H Y) := M p.val j
      have eq : (H * Y).col j = A.mulVec u :=
        congrArg (fun Z : Matrix (Fin r) J F ↦ Z.col j) fac
      rw [eq, Function.leftInverse_invFun (inject H hs small.le) u]
    · exact (congrFun (off i hi) j).symm
  exact ⟨loc, exactVal, by rw [exactVal]; exact add_sub_cancel_right ..⟩

/-- **At as many independent errors as checks, the locator returns every coordinate.**
If $|S|=r$ and the error rows there have rank $r$, with the same support, full-spark and
kernel assumptions over a field, the syndrome fills the whole check space. All check
columns are selected, including every intact coordinate whenever $S$ is proper.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.3, Proposition 5.15(2), p. 140;
this boundary failure belongs to the syndrome-span procedure studied here, not ordinary
evaluation-code distance. -/
theorem boundary (H : Matrix (Fin r) I F) (hs : FullSpark H) (C M : Matrix I J F) (S : Finset I)
    (size : S.card = r) (valid : ∀ j, C.col j ∈ ofParityCheck H) (off : ∀ i ∉ S, M i = 0)
    (rank : (M.submatrix (fun i : S ↦ i.val) id).rank = r) : locate H (C + M) = univ := by
  classical
  have z := (factor H hs C M S size.le valid off).2.2.trans rank
  have top : (H * (C + M)).mulVecLin.range = ⊤ :=
    Submodule.eq_top_of_finrank_eq (z.trans (finrank_fin_fun F).symm)
  unfold locate; rw [top]; simp

/-- **Uniqueness against all explanations using no more error rows.**
Over a field $F$, suppose one decomposition into valid streams and errors on $S$ satisfies the
full row rank condition with $|S|<r$.
Assume $H$ is full spark: every family of at most $r$ of its columns is linearly independent;
since $|S|<r$, each column outside $S$ is then independent of the columns indexed by $S$.
Any other decomposition of the same received matrix into
valid streams and errors supported on $T$ with $|T|\le |S|$ is identical, even without assuming
the competing error rows are independent. Its syndrome rank forces equality of the support sizes
and then full rank for the competing rows as well.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.3, Proposition 5.15(2), p. 140;
this pattern-dependent uniqueness exceeds what follows from half the ordinary minimum distance and
is proved here. -/
theorem unique (H : Matrix (Fin r) I F) (hs : FullSpark H) (C M D N : Matrix I J F) (S T : Finset I)
    (small : S.card < r) (size : T.card ≤ S.card) (same : C + M = D + N)
    (vC : ∀ j, C.col j ∈ ofParityCheck H) (vD : ∀ j, D.col j ∈ ofParityCheck H)
    (mS : ∀ i ∉ S, M i = 0) (nT : ∀ i ∉ T, N i = 0)
    (rank : (M.submatrix (fun i : S ↦ i.val) id).rank = S.card) : S = T ∧ M = N ∧ C = D := by
  have rk := (factor H hs C M S small.le vC mS).2.2.trans rank
  rw [same, (factor H hs D N T (size.trans small.le) vD nT).2.2] at rk
  have le := (rows N T).rank_le_card_height; rw [Fintype.card_coe] at le
  have nr : (rows N T).rank = T.card := le_antisymm le (size.trans_eq rk.symm)
  obtain ⟨e, f, g⟩ := recover H hs C M S small vC mS rank
  obtain ⟨e', f', g'⟩ := recover H hs D N T (size.trans_lt small) vD nT nr
  rw [same] at e f g; exact ⟨e.symm.trans e', f.symm.trans f', g.symm.trans g'⟩

omit [Fintype I] [Fintype J] in
/-- **Ordinary distance of the parity kernel over a finite field.**
Let $F$ be finite and let $H$ have $r<n$ check rows and $n$ coordinates with full spark.
The single-stream kernel has absolute minimum distance $r+1$: a nonzero word cannot
be supported on at most $r$ independent columns, and rank-nullity and Singleton give
the upper bound. Thus ordinary guaranteed unique decoding covers only $\lfloor r/2\rfloor$
errors, whereas the collaborative rank condition can hold for $r-1$ damaged rows.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.3, Construction 5.14 and Proposition 5.15(2), pp. 139–140;
the source gives ordinary unweighted full-field evaluation distance. The following distance
concerns a check kernel and is proved from independence without identifying the two codes. -/
theorem distance [Finite F] [DecidableEq F] {n : ℕ} (H : Matrix (Fin r) (Fin n) F)
    (hs : FullSpark H) (hr : r < n) : (ofParityCheck H).minDist = ↑(r + 1) := by
  classical
  have rk := H.mulVecLin.finrank_range_add_finrank_ker
  change H.rank + finrank F (ofParityCheck H) = _ at rk; rw [finrank_fin_fun] at rk
  have le := H.rank_le_card_height; rw [Fintype.card_fin] at le
  apply le_antisymm
  · have non : ofParityCheck H ≠ ⊥ := by intro bot; rw [bot] at rk; simp at rk; omega
    exact (minDist_le_of_ne_bot non).trans (ENat.natCast_le_natCast.mpr (by omega))
  · rw [minDist_eq_minWeight, le_minWeight_iff]; intro c hc ne; apply ENat.natCast_le_natCast.mpr
    let S := univ.filter fun i ↦ c i ≠ 0; by_contra! h
    have small : S.card ≤ r := by change hammingNorm c ≤ r; omega
    let u (i : S) := c i.val
    have zero : (cols H S).mulVec u = 0 := by
      funext j; have e := congrFun (mem_ofParityCheck.mp hc) j
      change (∑ i : S, H j i.val * c i.val) = 0
      rw [← S.sum_subtype (fun _ ↦ Iff.rfl) (fun i ↦ H j i * c i)]
      apply Eq.trans _ e; exact sum_subset (subset_univ S) fun i _ hi ↦ by simp_all [S]
    have uz : u = 0 := inject H hs small (zero.trans (mulVec_zero _).symm)
    apply ne; funext i; by_cases ci : c i = 0
    · exact ci
    · exact congrFun uz ⟨i, mem_filter.mpr ⟨mem_univ _, ci⟩⟩

/-- **Finite exhaustive decoder without a choice oracle.**
For an enumerable finite field and finite indexed coordinates and streams with decidable
equality, enumerate stream coefficients to test each check column for syndrome-span
membership. On the detected coordinates enumerate all possible error columns and sum
the solutions, padding by zeros outside. Under the recovery hypotheses there is exactly
one solution per stream. This finite implementation is not a fast solver.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.3, Construction 5.14, p. 139; the exhaustive interleaved decoder here is separate from the encoding in the source. -/
def finiteSolve [Fintype F] [DecidableEq F] [DecidableEq J] [DecidableEq I]
    (H : Matrix (Fin r) I F) (Y : Matrix I J F) : Matrix I J F := by
  let S := univ.filter fun i ↦ ∃ v : J → F, (H * Y).mulVec v = H.col i
  let A := H.submatrix id (fun z : S ↦ z.val)
  exact of fun i j ↦ if hi : i ∈ S then
    ∑ v ∈ univ.filter (fun v : S → F ↦ A.mulVec v = (H * Y).col j), v ⟨i, hi⟩ else 0

/-- **Correctness of exhaustive value recovery.**
Over an enumerated finite field, for $t<r$ supported rows of rank $t$, valid transmitted
streams and full-spark checks, finite enumeration yields the actual error entries. The
field and index equality instances serve the finite searches; they are not extra distance
or probabilistic assumptions.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.3, Proposition 5.15(2), p. 140; this computation of the shared errors is proved for the local decoder. -/
theorem finite_correct [Fintype F] [DecidableEq F] [DecidableEq J] [DecidableEq I]
    (H : Matrix (Fin r) I F) (hs : FullSpark H) (C M : Matrix I J F) (S : Finset I)
    (small : S.card < r) (valid : ∀ j, C.col j ∈ ofParityCheck H) (off : ∀ i ∉ S, M i = 0)
    (rk : (M.submatrix (fun i : S ↦ i.val) id).rank = S.card) : finiteSolve H (C + M) = M := by
  let Y := C + M; let T := univ.filter fun i ↦ ∃ v : J → F, (H * Y).mulVec v = H.col i
  have actual : T = locate H Y := by
    ext i; simp only [T, locate, mem_filter, LinearMap.mem_range, mulVecLin_apply]
  have loc : T = S := actual.trans (recover H hs C M S small valid off rk).1
  have fac := (factor H hs C M S small.le valid off).1; subst S
  apply Matrix.ext; intro i j; unfold finiteSolve; dsimp only [of_apply]; split_ifs with hi
  · let u (p : T) := M p.val j
    have eq : (H * Y).col j = (cols H T).mulVec u :=
        congrArg (fun Z : Matrix (Fin r) J F ↦ Z.col j) fac
    change (∑ v ∈ univ.filter (fun v ↦ (cols H T).mulVec v = (H * Y).col j), v ⟨i, hi⟩) = _
    simp only [eq, (inject H hs small.le).eq_iff, filter_eq', mem_univ, ite_true,
      sum_singleton]; rfl
  · exact (congrFun (off i hi) j).symm

end Cslib.CodingTheory.InterleavedSyndrome

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Sandpile
public import MathlibExt.Combinatorics.SimpleGraph.MatrixTree
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Matrix.Adjugate
import MathlibExt.Combinatorics.SimpleGraph.KirchhoffEffectiveResistance
import MathlibExt.Combinatorics.EndpointMapMultigraph.WeightedDartLaplacian

/-!
# Graphical parking representatives in the reduced firing lattice

We use positive parking labels: subtracting one from every non-sink coordinate gives the
usual nonnegative reduced divisor. A script is a simultaneous integer firing vector with
the sink held at zero. Multiplicities are counted, without collapsing parallel edges.
-/

namespace SimpleGraph.EdgeIndexedMultigraph

open Sandpile Matrix Finset
open MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted (IsSpanningTree)
open MathlibExt.GraphTheory.KirchhoffEffectiveResistanceWanted (weighted_matrix_tree)

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
variable (M : EdgeIndexedMultigraph V E) (s : V)

/-- **Grounded firing matrix of a loopless multigraph.** Delete the sink row and column;
keep the full vertex degrees on the diagonal and the negatives of the edge multiplicities
off the diagonal. Subtracting this matrix times a firing script is simultaneous firing.

Source: Baker and Shokrieh, *Chip-firing games, potential theory on graphs, and spanning
trees*, [§3, p. 4, Laplacian and reduced Laplacian](https://arxiv.org/pdf/1107.1313v2#page=4). -/
@[expose] public noncomputable def firingMatrix : Matrix (NonSink s) (NonSink s) ℤ :=
  diagonal (fun i => (M.degree i.val : ℤ)) - of fun i j => (M.edgeMultiplicity i.val j.val : ℤ)

private abbrev cfg := NonSink s → ℤ
private noncomputable abbrev L := M.firingMatrix s
private noncomputable abbrev F := (L M s).mulVecLin
private abbrev mark (S : Finset (NonSink s)) : cfg s := fun i => if i ∈ S then 1 else 0

private lemma apply_script (x : cfg s) (i : NonSink s) :
    F M s x i = (M.edgeMultiplicity i.val s : ℤ) * x i +
      ∑ j, (M.edgeMultiplicity i.val j.val : ℤ) * (x i - x j) := by
  change ((diagonal _ - of _) *ᵥ x) i = _
  rw [sub_mulVec, Pi.sub_apply, mulVec_diagonal]; unfold mulVec dotProduct
  simp only [of_apply, mul_sub, sum_sub_distrib, ← sum_mul, M.degree_eq_sink_add_degreeWithin s i,
    degreeWithin, Nat.cast_add, Nat.cast_sum]; ring

private lemma fire_set (S : Finset (NonSink s)) (i : NonSink s) :
    F M s (mark s S) i = if i ∈ S then (M.degreeOutside s univ S i : ℤ) else
      -(M.degreeWithin s S i : ℤ) := by
  classical
  rw [apply_script]; by_cases hi : i ∈ S
  · simp only [hi, ite_true, mark, mul_one, degreeOutside, degreeWithin, Nat.cast_add, Nat.cast_sum]
    congr 1; rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ S)]
    simp only [mul_sub, mul_one, mul_ite, mul_zero, ← sum_filter, filter_mem_eq_inter, univ_inter,
      sum_sub_distrib]
  · simp only [mark, hi, ite_false, mul_zero, zero_add, zero_sub, mul_neg, mul_ite, mul_one,
      mul_zero, sum_neg_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter, degreeWithin,
      Nat.cast_sum]

private lemma positive_after_set {p : cfg s} (pos : ∀ i, 0 < p i) (S : Finset (NonSink s))
    (bad : ∀ i ∈ S, (M.degreeOutside s univ S i : ℤ) < p i) :
    ∀ i, 0 < p i - F M s (mark s S) i := by
  intro i; rw [fire_set]; by_cases hi : i ∈ S
  · simpa [hi] using bad i hi
  · simp only [hi, ite_false, sub_neg_eq_add]; have := pos i; positivity

private lemma fire_max (x : cfg s) (a : NonSink s) (pos : 0 < x a) (maxi : ∀ j, x j ≤ x a) :
    let S := univ.filter (fun j => x j = x a)
    ∀ i ∈ S, M.degreeOutside s univ S i ≤ F M s x i := by
  intro S i hi
  have eq := (mem_filter.mp hi).2
  have le (j : NonSink s) : mark s S i - mark s S j ≤ x i - x j := by
    by_cases hj : j ∈ S
    · have ej := (mem_filter.mp hj).2; simp [mark, hi, hj]; omega
    · have ne : x j ≠ x a := fun h => hj (mem_filter.mpr ⟨mem_univ _, h⟩)
      have := maxi j; simp [mark, hi, hj]; omega
  have sub := sum_le_sum (s := univ) (fun j _ => mul_le_mul_of_nonneg_left (le j)
    (by positivity : 0 ≤ (M.edgeMultiplicity i.val j.val : ℤ)))
  have li : mark s S i ≤ x i := by simp [mark, hi]; omega
  have sink := mul_le_mul_of_nonneg_left li (by positivity : 0 ≤ (M.edgeMultiplicity i.val s : ℤ))
  have h := add_le_add sink sub
  rw [← apply_script, ← apply_script, fire_set] at h; simpa [hi] using h

/-- **Least action for a parking representative.** If $p$ is a positive graphical parking
function and $p-Lz$ is still strictly positive at every non-sink vertex, every coordinate
of the integer firing script $z$ is nonpositive. Conversely this property, together with
positivity, characterizes parking. No connectedness assumption is needed for the test.

Source: Baker and Shokrieh, [Lemma 4.11(a), p. 10](https://arxiv.org/pdf/1107.1313v2#page=10),
with the sink value of the script set to zero. Necessity uses its maximum level set;
the converse tests indicators of failed parking subsets. -/
public theorem isParking_iff_least_action (p : NonSink s → ℤ) : M.IsParking s p ↔
    (∀ i, 0 < p i) ∧ ∀ z : NonSink s → ℤ,
      (∀ i, 0 < p i - (M.firingMatrix s *ᵥ z) i) → ∀ i, z i ≤ 0 := by
  classical
  constructor
  · intro park; refine ⟨fun i => park.1 i (mem_univ _), ?_⟩
    intro z ok j; by_contra! pos
    obtain ⟨a, _, maxi⟩ := exists_max_image univ z ⟨j, mem_univ _⟩
    let S := univ.filter (fun i => z i = z a)
    obtain ⟨i, hi, small⟩ := park.2 S ⟨a, by simp [S]⟩ (subset_univ _)
    have h := fire_max M s z a (pos.trans_le (maxi j (mem_univ _)))
      (fun i => maxi i (mem_univ _)) i hi
    have h' : 0 < p i - F M s z i := ok i
    change (M.degreeOutside s univ S i : ℤ) ≤ F M s z i at h; omega
  · rintro ⟨positive, least⟩; refine ⟨fun i _ => positive i, fun S non _ => ?_⟩
    by_contra! bad
    have ok := positive_after_set M s positive S bad
    obtain ⟨i, hi⟩ := non; have le := least _ ok i; simp [mark, hi] at le

private lemma least (p : cfg s) (park : M.IsParking s p) (z : cfg s)
    (ok : ∀ i, 0 < p i - F M s z i) : ∀ i, z i ≤ 0 :=
  ((M.isParking_iff_least_action s p).mp park).2 z ok

private lemma monotone_inverse (conn : M.underlying.Connected) {z : cfg s}
    (hz : 0 ≤ F M s z) : 0 ≤ z := by
  have h := least M s _ (M.isParking_one s conn) (-z) (fun i => by
    rw [map_neg]; change 0 < 1 - -F M s z i; have hh : 0 ≤ F M s z i := hz i; omega)
  intro i; change 0 ≤ z i; have hh : -z i ≤ 0 := h i; omega

private lemma det_ne (conn : M.underlying.Connected) : (L M s).det ≠ 0 := by
  have ker : (F M s).ker = ⊥ := LinearMap.ker_eq_bot'.mpr (fun z hz => by
    apply le_antisymm
    · have neg := monotone_inverse M s conn (z := -z) (by rw [map_neg, hz, neg_zero])
      intro i; have := neg i; change 0 ≤ -z i at this; change z i ≤ 0; omega
    · exact monotone_inverse M s conn hz.ge)
  rw [← LinearMap.det_toLin', Matrix.toLin'_apply']; intro eq
  exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp eq) ker

private lemma clearing (x : cfg s) : ∃ z : cfg s, F M s z = (L M s).det ^ 2 • x := by
  refine ⟨(L M s).adjugate *ᵥ ((L M s).det • x), ?_⟩
  change L M s *ᵥ ((L M s).adjugate *ᵥ _) = _
  rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, smul_smul, sq]

omit [Fintype V] in
private lemma symm : (L M s)ᵀ = L M s := by
  ext i j; simp only [L, firingMatrix, transpose_apply, Matrix.sub_apply, of_apply]
  rw [M.edgeMultiplicity_comm]; by_cases e : i = j <;> simp [e, Ne.symm]

private lemma potential (conn : M.underlying.Connected) :
    ∃ (h : cfg s) (k : ℤ), 0 < k ∧ 0 ≤ h ∧ ∀ z, h ⬝ᵥ F M s z = k * ∑ i, z i := by
  obtain ⟨h, eq⟩ := clearing M s (1 : cfg s)
  have pos := sq_pos_of_ne_zero (det_ne M s conn)
  have non : 0 ≤ F M s h := by rw [eq]; intro i; change 0 ≤ (L M s).det ^ 2 * 1; positivity
  refine ⟨h, _, pos, monotone_inverse M s conn non, fun z => ?_⟩
  change h ⬝ᵥ (L M s *ᵥ z) = _
  rw [dotProduct_mulVec, ← mulVec_transpose, symm M s]; change (F M s h) ⬝ᵥ z = _
  rw [eq]; simp [dotProduct, Finset.mul_sum]

private lemma has_positive (conn : M.underlying.Connected) (b : cfg s) :
    ∃ z : cfg s, ∀ i, 0 < b i - F M s z i := by
  let x (i : NonSink s) := |b i| + 1
  obtain ⟨z, eq⟩ := clearing M s x
  have pos := sq_pos_of_ne_zero (det_ne M s conn)
  refine ⟨-z, fun i => ?_⟩; rw [map_neg, eq]
  change 0 < b i - -((L M s).det ^ 2 * (|b i| + 1))
  have mul := mul_le_mul_of_nonneg_right (show 1 ≤ (L M s).det ^ 2 by omega)
    (show 0 ≤ |b i| + 1 by positivity)
  have := neg_abs_le (b i); omega

/-- **Greatest admissible firing script.** For an arbitrary integer input $b$ on the
non-sink vertices of a connected finite multigraph, consider all integer scripts $z$ such
that $b-Lz$ is strictly positive. There is a greatest one in the coordinatewise order,
and its residual $b-Lz$ is a graphical parking function. The script may be negative.

Sources:
- Baker and Shokrieh,
  [Lemmas 4.10–4.11 and Corollary 4.13, pp. 9–10](https://arxiv.org/pdf/1107.1313v2#page=10), for
  existence of an effective representative off the sink and least action. Grounding the script at
  the sink and writing the residual as $b-Lz$ gives the greatest admissible script.
- Their
  [Proposition 4.5(b), (4.7), and Lemma 4.8, pp. 8–9](https://arxiv.org/pdf/1107.1313v2#page=8),
  gives a linear potential decreasing by the size of each fired set. Here an integral multiple of
  it is used with the one-based labels of Selig and Zhu,
  [Definition 1.2 and Remark 1.3, p. 4](https://arxiv.org/pdf/2506.23237v1#page=4). -/
public theorem exists_greatest_parking_script (conn : M.underlying.Connected) (b : NonSink s → ℤ) :
    ∃ z : NonSink s → ℤ, M.IsParking s (b - M.firingMatrix s *ᵥ z) ∧
      IsGreatest {w : NonSink s → ℤ | ∀ i, 0 < b i - (M.firingMatrix s *ᵥ w) i} z := by
  classical
  obtain ⟨h, k, kpos, hn, pot⟩ := potential M s conn
  let p (z : cfg s) := b - F M s z
  let ok (z : cfg s) := ∀ i, 0 < p z i
  let weight (z : cfg s) := h ⬝ᵥ p z
  have non {z : cfg s} (hz : ok z) : 0 ≤ weight z :=
    sum_nonneg fun i _ => mul_nonneg (hn i) (hz i).le
  obtain ⟨z, hz, minimal⟩ := exists_minimalFor_of_wellFoundedLT ok (fun z => (weight z).toNat)
    (has_positive M s conn b)
  -- A nonempty fireable subset strictly lowers the integer potential.
  have park : M.IsParking s (p z) := by
    refine ⟨fun i _ => hz i, fun S nS _ => ?_⟩; by_contra! bad
    let y := z + mark s S
    have res : p y = p z - F M s (mark s S) := by dsimp only [p, y]; rw [map_add]; abel
    have legal : ok y := by
      intro i; rw [res]; exact positive_after_set M s hz S bad i
    have cost : weight y = weight z - k * (S.card : ℤ) := by
      dsimp only [weight]; rw [res, dotProduct_sub, pot]; simp [mark]
    have ps : (0 : ℤ) < S.card := by exact_mod_cast nS.card_pos
    have lt : (weight y).toNat < (weight z).toNat := by
      have py := non legal; have pz := non hz; have := mul_pos kpos ps; omega
    exact lt.not_ge (minimal legal lt.le)
  refine ⟨z, park, hz, fun y hy => ?_⟩
  have hle := least M s (p z) park (y-z) (fun i => by
    rw [map_sub]; change 0 < (b i - F M s z i) - (F M s y i - F M s z i)
    have hh : 0 < b i - F M s y i := hy i; omega)
  intro i; change y i ≤ z i; have hh : y i - z i ≤ 0 := hle i; omega

/-- **Unique graphical parking function in every reduced firing class.** The finite
loopless multigraph is connected and the sink is fixed. Every integer configuration has a
unique positive parking representative modulo the integer column lattice of the reduced
Laplacian, and the script taking it to that representative is unique as well.

Sources:
- Baker and Norine, [§3.1, Proposition 3.1, p. 12](https://arxiv.org/pdf/math/0608360v3#page=12),
  for the unique reduced divisor in each class; Baker and Shokrieh,
  [Lemmas 4.10–4.11 and Corollary 4.13, pp. 9–10](https://arxiv.org/pdf/1107.1313v2#page=10), give
  the least-action proof. Fixing the script at the sink also gives script uniqueness.
- Selig and Zhu, [Definition 1.2 and Remark 1.3, p. 4](https://arxiv.org/pdf/2506.23237v1#page=4),
  for shifting the usual nonnegative labels up by one. -/
public theorem existsUnique_parking_script (conn : M.underlying.Connected) (b : NonSink s → ℤ) :
    ∃! z : NonSink s → ℤ, M.IsParking s (b - M.firingMatrix s *ᵥ z) := by
  obtain ⟨z, hz, great⟩ := M.exists_greatest_parking_script s conn b
  refine ⟨z, hz, fun y hy => le_antisymm (great.2 (fun i => hy.1 i (mem_univ _))) ?_⟩
  have hle := least M s _ hy (z-y) (fun i => by
    rw [map_sub]; have := hz.1 i (mem_univ _)
    change 0 < (b i - F M s y i) - (F M s z i - F M s y i)
    change 0 < b i - F M s z i at this; omega)
  intro i; change z i ≤ y i; have hh : z i - y i ≤ 0 := hle i; omega

/-- **Parking configurations parametrize the integer firing quotient.** For a finite connected
loopless multigraph the ordinary quotient map restricted to the positive graphical parking
functions is bijective. These representatives are a set, not an additive subgroup.

Source: Baker and Norine,
[§3.1, Proposition 3.1, p. 12](https://arxiv.org/pdf/math/0608360v3#page=12), and Baker and
Shokrieh,
[Lemmas 4.10–4.11 and Corollary 4.13, pp. 9–10](https://arxiv.org/pdf/1107.1313v2#page=10), for
uniqueness of the reduced divisor in each equivalence class. Here the sink coordinate is suppressed
and the non-sink labels are shifted up by one. -/
public theorem parking_quotient_bijective (conn : M.underlying.Connected) :
    Function.Bijective (fun p : {p : NonSink s → ℤ // M.IsParking s p} =>
      (LinearMap.range (M.firingMatrix s).mulVecLin).mkQ p.val) := by
  let f := F M s
  constructor
  · intro p q eq
    obtain ⟨z, hz⟩ := (Submodule.Quotient.eq f.range).mp eq
    have sol : M.IsParking s (p.val - (M.firingMatrix s *ᵥ z)) := by
      change M.IsParking s (p.val - f z); rw [hz, sub_sub_cancel]; exact q.prop
    obtain ⟨_, _, unique⟩ := M.existsUnique_parking_script s conn p.val
    have zero : M.IsParking s (p.val - (M.firingMatrix s *ᵥ 0)) := by simpa using p.prop
    have same := (unique z sol).trans (unique 0 zero).symm
    subst z; rw [map_zero] at hz; exact Subtype.ext (sub_eq_zero.mp hz.symm)
  · intro c; obtain ⟨b, rfl⟩ := f.range.mkQ_surjective c
    obtain ⟨z, park, _⟩ := M.existsUnique_parking_script s conn b
    refine ⟨⟨_, park⟩, ?_⟩; apply (Submodule.Quotient.eq f.range).mpr
    exact ⟨-z, by change f (-z) = b - f z - b; rw [map_neg]; abel⟩

/-- **Number of parking functions and recurrent configurations.** On a connected finite
loopless multigraph with a chosen sink, both counts equal the absolute determinant of its
reduced integer Laplacian. Parallel edges contribute their actual multiplicities.
Recurrence here is the existing stable, no-forbidden-subconfiguration predicate.

Sources:
- Postnikov and Shapiro,
  [§2, pp. 3–4, Theorem 2.1](https://math.mit.edu/~apost/papers/monomial.pdf#page=4), identifies
  the parking count with the determinant and the number of rooted spanning trees. The result here
  specializes to an undirected graph with distinct parallel edges.
- Postnikov and Shapiro's
  [Theorem 13.4, p. 31](https://math.mit.edu/~apost/papers/monomial.pdf#page=31), attributes the
  dynamical recurrent quotient and determinant count to Dhar. Their
  [Lemma 13.6 and Corollary 13.7, p. 32](https://math.mit.edu/~apost/papers/monomial.pdf#page=32)
  distinguish stable-and-allowed configurations from dynamical recurrence; the corollary credits
  Gabrielov. Here recurrence is the structural predicate. The positive convention of Selig and Zhu,
  [Definition 1.2 and Remark 1.3, p. 4](https://arxiv.org/pdf/2506.23237v1#page=4), turns the
  complement into $p\mapsto\deg-p$; see their
  [Theorem 1.9, p. 7](https://arxiv.org/pdf/2506.23237v1#page=7). -/
public theorem parking_recurrent_card (conn : M.underlying.Connected) :
    Nat.card {p : NonSink s → ℤ // M.IsParking s p} = (M.firingMatrix s).det.natAbs ∧
    Nat.card {c : NonSink s → ℤ // IsRecurrent M s c} = (M.firingMatrix s).det.natAbs := by
  let f := F M s
  let e := LinearEquiv.ofInjective f (Matrix.mulVec_injective_of_det_ne_zero (det_ne M s conn))
  have det := Submodule.natAbs_det_equiv f.range e
  change (LinearMap.det f).natAbs = _ at det
  rw [show LinearMap.det f = (L M s).det from LinearMap.det_toLin' _] at det
  have p :=
    (Nat.card_congr (Equiv.ofBijective _ (M.parking_quotient_bijective s conn))).trans det.symm
  exact ⟨p, (Nat.card_congr (Set.BijOn.equiv (M.degreeComplement s)
    (M.bijOn_recurrent_parking s))).trans p⟩

/-- **Each integer firing class has one recurrent representative.** For the stable,
no-forbidden-subconfiguration definition of recurrence, the quotient projection restricted
to recurrent configurations is bijective on a connected loopless multigraph. Degree
complement acts on classes by negation followed by translation, not by the identity.

Sources:
- Baker and Norine, [§3.1, Proposition 3.1, p. 12](https://arxiv.org/pdf/math/0608360v3#page=12),
  for reduced representatives; Postnikov and Shapiro,
  [Lemma 13.6 and Corollary 13.7, p. 32](https://math.mit.edu/~apost/papers/monomial.pdf#page=32),
  for the distinction between stable-and-allowed and dynamical recurrence. Their
  [Theorem 13.4, p. 31](https://math.mit.edu/~apost/papers/monomial.pdf#page=31), credits Dhar for
  the dynamical sandpile quotient and count.
- Selig and Zhu, [Theorem 1.9, p. 7](https://arxiv.org/pdf/2506.23237v1#page=7), for the
  positive-label degree complement. Here the quotient map for the structural predicate follows from
  the parking bijection and the operation of subtracting a class from the degree class. -/
public theorem recurrent_quotient_bijective (conn : M.underlying.Connected) :
    Function.Bijective (fun c : {c : NonSink s → ℤ // IsRecurrent M s c} =>
      (LinearMap.range (M.firingMatrix s).mulVecLin).mkQ c.val) := by
  let Q := (F M s).range.mkQ
  let d (i : NonSink s) : ℤ := M.degree i.val
  let e := Set.BijOn.equiv (M.degreeComplement s) (M.bijOn_recurrent_parking s)
  let project (p : {p : cfg s // M.IsParking s p}) := Q p.val
  have same : (fun c : {c : cfg s // IsRecurrent M s c} => Q c.val) =
      (Equiv.subLeft (Q d)) ∘ project ∘ e := by
    funext c
    change Q c.val = Q d - Q (M.degreeComplement s c.val)
    have hc : M.degreeComplement s c.val = d - c.val :=
      funext fun i => M.degreeComplement_apply s c.val i
    rw [hc, map_sub, sub_sub_cancel]
  rw [same]
  exact ((Equiv.subLeft (Q d)).bijective.comp (M.parking_quotient_bijective s conn)).comp
    e.bijective

-- A strictly decreasing integer potential certifies termination of the following
-- set-firings; its explicit scale is immaterial. The proof applies to every choice.
/-- **A positive-preserving set firing.** Fire each member of a nonempty non-sink set once,
leaving a strictly positive residual. This is a simultaneous reduction step for parking
labels, not an assertion that individual topplings are legal in the sandpile dynamics.

Source: Baker and Norine,
[§3.1, Proposition 3.1, p. 12](https://arxiv.org/pdf/math/0608360v3#page=12), and Baker and
Shokrieh, [§4.3, pp. 9–10](https://arxiv.org/pdf/1107.1313v2#page=9), for simultaneous firing of a
nonempty set away from the sink. Here positivity of both configurations accounts for the shift of
labels by one. -/
@[expose] public def ParkingStep (p q : NonSink s → ℤ) : Prop :=
  (∀ i, 0 < p i) ∧ (∀ i, 0 < q i) ∧ ∃ S : Finset (NonSink s), S.Nonempty ∧
    q = p - (M.firingMatrix s *ᵥ (fun i => if i ∈ S then 1 else 0))

/-- **Parking is the normal form for positive-preserving set firings.** From a positive
configuration one can take a reduction step if and only if it is not parking. On a
connected finite graph every chain of such steps terminates, independently of which
available set is chosen.

Source: Baker and Shokrieh,
[Proposition 4.5(b), (4.7), and Lemma 4.8, pp. 8–9](https://arxiv.org/pdf/1107.1313v2#page=8):
firing a set decreases the linear total potential by its cardinality, and the potential is
nonnegative on configurations effective off the sink. Their
[Theorems 4.12 and 4.14, pp. 10–11](https://arxiv.org/pdf/1107.1313v2#page=10), use distinct
quadratic and linear functions. Here an integral multiple of the linear potential proves
well-foundedness for every choice of a positive-preserving set firing. -/
public theorem parking_reduction_terminates (conn : M.underlying.Connected) :
    WellFounded (fun q p => M.ParkingStep s p q) ∧ ∀ p : NonSink s → ℤ, (∀ i, 0 < p i) →
      (M.IsParking s p ↔ ¬∃ q, M.ParkingStep s p q) := by
  obtain ⟨h, k, kpos, hn, pot⟩ := potential M s conn
  constructor
  · refine (measure (fun p : cfg s => (h ⬝ᵥ p).toNat)).wf.mono ?_
    rintro q p ⟨hp, hq, S, non, eq⟩
    have cost : h ⬝ᵥ q = h ⬝ᵥ p - k * (S.card : ℤ) := by
      rw [eq, dotProduct_sub]
      rw [show (L M s *ᵥ mark s S) = F M s (mark s S) from rfl, pot]
      simp [mark]
    have nonneg : 0 ≤ h ⬝ᵥ q := sum_nonneg fun i _ => mul_nonneg (hn i) (hq i).le
    have pos := mul_pos kpos (Nat.cast_pos.mpr non.card_pos : (0 : ℤ) < S.card)
    change (h ⬝ᵥ q).toNat < (h ⬝ᵥ p).toNat; omega
  · intro p hp; constructor
    · rintro park ⟨q, _, hq, S, non, rfl⟩; have le := least M s _ park (mark s S) hq
      obtain ⟨v, hv⟩ := non; simpa [mark, hv] using le v
    · intro no; refine ⟨fun i _ => hp i, fun S non _ => ?_⟩; by_contra! bad
      apply no; refine ⟨p - F M s (mark s S), hp, ?_, S, non, rfl⟩
      exact positive_after_set M s hp S bad

/-- **All maximal legal reductions have the same parking endpoint.** From any strictly
positive starting labels, some finite sequence of positive-preserving set firings ends at
a parking configuration. There is precisely one reachable parking endpoint. Together with
well-foundedness this holds for any choice of fireable sets, not just a fixed burning order.

Sources:
- Baker and Norine, [§3.1, Proposition 3.1, p. 12](https://arxiv.org/pdf/math/0608360v3#page=12),
  and Baker and Shokrieh,
  [Lemmas 4.10–4.11 and Corollary 4.13, pp. 9–10](https://arxiv.org/pdf/1107.1313v2#page=10), for
  the unique reduced representative.
- Baker and Shokrieh,
  [Proposition 4.5(b), (4.7), and Lemma 4.8, pp. 8–9](https://arxiv.org/pdf/1107.1313v2#page=8),
  for linear descent by set cardinality. The reachable normal form here combines that descent with
  uniqueness; it does not fix a burning order. -/
public theorem parking_normal_form (conn : M.underlying.Connected) (p : NonSink s → ℤ)
    (positive : ∀ i, 0 < p i) :
    ∃! q, Relation.ReflTransGen (M.ParkingStep s) p q ∧ M.IsParking s q := by
  obtain ⟨wf, terminal⟩ := M.parking_reduction_terminates s conn
  have reaches (x : cfg s) : (∀ i, 0 < x i) →
      ∃ y, Relation.ReflTransGen (M.ParkingStep s) x y ∧ M.IsParking s y := by
    induction x using wf.induction with
    | h x ih =>
      intro hx; by_cases park : M.IsParking s x
      · exact ⟨x, .refl, park⟩
      have step := ((terminal x hx).not.mp park); push Not at step
      obtain ⟨z, hz⟩ := step; obtain ⟨y, path, hp⟩ := ih z hz hz.2.1
      exact ⟨y, path.head hz, hp⟩
  let f := F M s
  have same {x y : cfg s} (r : Relation.ReflTransGen (M.ParkingStep s) x y) :
      f.range.mkQ x = f.range.mkQ y := by
    induction r with
    | refl => rfl
    | tail _ step ih =>
      apply ih.trans; obtain ⟨_, _, S, _, rfl⟩ := step; apply (Submodule.Quotient.eq f.range).mpr
      exact ⟨mark s S, by simp; rfl⟩
  obtain ⟨q, r, hq⟩ := reaches p positive
  refine ⟨q, ⟨r, hq⟩, fun y ⟨ry, hy⟩ => ?_⟩
  exact congrArg Subtype.val ((M.parking_quotient_bijective s conn).1
    (a₁ := ⟨y, hy⟩) (a₂ := ⟨q, hq⟩)
    ((same ry).symm.trans (same r)))

private def countEdge (e : Sym2 V) : ℕ := (univ.filter fun a : E => M.ends a = e).card

private lemma total_row (v : NonSink s) : M.degree v.val = ∑ w : V, M.edgeMultiplicity v.val w := by
  rw [M.degree_eq_sink_add_degreeWithin s v, Fintype.sum_eq_add_sum_subtype_ne _ s]; rfl

private lemma weighted_trees_at_sink :
    (∑ᶠ T : {T : M.underlying.Subgraph // IsSpanningTree T},
      ∏ᶠ e ∈ T.val.edgeSet, (countEdge M e : ℝ)) = ((L M s).det : ℝ) := by
  classical
  let G := M.underlying
  let c (e : Sym2 V) : ℝ := countEdge M e
  rw [weighted_matrix_tree G c s]
  have eq : (EndpointMapMultigraph.laplacian (fun d : G.Dart => d.fst) (fun d => d.snd)
      (fun d => c d.edge / 2)).submatrix (Subtype.val : NonSink s → V) Subtype.val =
        (Int.castRingHom ℝ).mapMatrix (L M s) := by
    ext i j
    rw [Matrix.submatrix_apply, EndpointMapMultigraph.laplacian_dart_apply]
    change (if i.val = j.val then ∑ k ∈ G.neighborFinset i.val, (M.edgeMultiplicity i.val k : ℝ)
      else if G.Adj i.val j.val then -(M.edgeMultiplicity i.val j.val : ℝ) else 0) =
        ((diagonal (fun i : NonSink s => (M.degree i.val : ℤ)) i j -
          (M.edgeMultiplicity i.val j.val : ℤ) : ℤ) : ℝ)
    by_cases ij : i = j
    · subst j; simp only [ite_true, diagonal_apply_eq, M.edgeMultiplicity_self, Nat.cast_zero,
        sub_zero, Int.cast_natCast]
      rw [total_row M s, Nat.cast_sum]; apply sum_subset (subset_univ _)
      intro v _ nv; have na : ¬ G.Adj i.val v := fun a => nv ((G.mem_neighborFinset ..).mpr a)
      have zero : M.edgeMultiplicity i.val v = 0 :=
        Nat.eq_zero_of_not_pos (fun pos => na ((M.edgeMultiplicity_pos_iff_adj ..).mp pos))
      simp [zero]
    · have ne : i.val ≠ j.val := fun eq => ij (Subtype.ext eq)
      have iff : G.Adj i.val j.val ↔ 0 < M.edgeMultiplicity i.val j.val :=
        (M.edgeMultiplicity_pos_iff_adj ..).symm
      by_cases adj : G.Adj i.val j.val
      · simp [ne, ij, adj]
      · have zero := Nat.eq_zero_of_not_pos (iff.not.mp adj); simp [ne, ij, adj, zero]
  rw [eq, ← RingHom.map_det]; rfl

/-- **Parking functions count spanning trees with parallel-edge choices.** On a connected
finite loopless multigraph, take a spanning tree of the underlying simple graph and choose
one original edge above each of its edges. The number of such decorated spanning trees
is exactly the number of positive graphical parking functions, for any choice of sink.
No ordering of edges and no particular burning bijection enters the count.

Sources:
- Postnikov and Shapiro,
  [§2, pp. 3–4, Theorem 2.1](https://math.mit.edu/~apost/papers/monomial.pdf#page=4), states the
  determinant and tree count for nonnegative graphical parking functions. In the undirected case
  each spanning tree has a unique orientation toward the sink and parallel-edge choices retain
  their multiplicity. Selig and Zhu,
  [Definition 1.2 and Remark 1.3, p. 4](https://arxiv.org/pdf/2506.23237v1#page=4), uses the
  equivalent positive convention.
- Cori and Le Borgne's ordered burning bijection, as stated in Baker and Shokrieh,
  [§5, Theorem 5.1, pp. 12–13](https://arxiv.org/pdf/1107.1313v2#page=12), is not constructed here:
  the equality of counts follows from weighted Kirchhoff on the underlying simple graph. -/
public theorem parking_card_spanning_trees (conn : M.underlying.Connected) :
    Nat.card {p : NonSink s → ℤ // M.IsParking s p} =
      Nat.card (Σ T : {T : M.underlying.Subgraph // IsSpanningTree T},
        (e : T.val.edgeSet) → {a : E // M.ends a = e.val}) := by
  classical
  let Trees := {T : M.underlying.Subgraph // IsSpanningTree T}
  let _ := Fintype.ofFinite Trees
  let _ (T : Trees) := Fintype.ofFinite T.val.edgeSet
  have fiber (e : Sym2 V) : Nat.card {a : E // M.ends a = e} = countEdge M e := by
    simp [Nat.card_eq_fintype_card, Fintype.card_subtype, countEdge]
  have w := weighted_trees_at_sink M s
  rw [finsum_eq_sum_of_fintype] at w
  have prodEq (T : Trees) : (∏ᶠ e ∈ T.val.edgeSet, (countEdge M e : ℝ)) =
      ((∏ e : T.val.edgeSet, countEdge M e.val : ℕ) : ℝ) := by
    rw [finprod_mem_eq_finite_toFinset_prod _ (Set.toFinite _), Nat.cast_prod]
    exact Finset.prod_subtype _ (fun _ => Set.Finite.mem_toFinset _) _
  change (∑ T : Trees, _) = _ at w
  simp_rw [prodEq] at w
  have det : (L M s).det = (∑ T : Trees, ∏ e : T.val.edgeSet, countEdge M e.val : ℕ) := by
    exact_mod_cast w.symm
  rw [(M.parking_recurrent_card s conn).1, det, Int.natAbs_natCast, Nat.card_sigma]
  apply sum_congr rfl; intro T _; rw [Nat.card_pi]; simp_rw [fiber]

/-- **Changing the sink preserves both parking and recurrent counts.** The labels and the
allowed firings depend on the sink, but their numbers do not: both count the same indexed
spanning trees of the connected multigraph.

Sources:
- Postnikov and Shapiro,
  [§2, pp. 3–4, Theorem 2.1](https://math.mit.edu/~apost/papers/monomial.pdf#page=4), for the
  rooted spanning-tree count. In an undirected graph each tree has a unique orientation toward any
  prescribed root, so its count does not depend on the sink.
- Selig and Zhu, [Theorem 1.9, p. 7](https://arxiv.org/pdf/2506.23237v1#page=7), for the
  positive-label complement relating that count to the structural recurrent count. -/
public theorem parking_card_change_sink (conn : M.underlying.Connected) (t : V) :
    Nat.card {p : NonSink s → ℤ // M.IsParking s p} =
      Nat.card {p : NonSink t → ℤ // M.IsParking t p} ∧
    Nat.card {c : NonSink s → ℤ // IsRecurrent M s c} =
      Nat.card {c : NonSink t → ℤ // IsRecurrent M t c} := by
  have h := (M.parking_card_spanning_trees s conn).trans (M.parking_card_spanning_trees t conn).symm
  obtain ⟨a, b⟩ := M.parking_recurrent_card s conn; obtain ⟨c, d⟩ := M.parking_recurrent_card t conn
  exact ⟨h, b.trans (a.symm.trans (h.trans (c.trans d.symm)))⟩

/-- **Integral inverse-Laplacian energy of positive parking labels.** For reduced Laplacian
$L$ and labels $p$, sum the squares of the coordinates of $\operatorname{adj}(L)(p-1)$.
On a connected graph this equals $\det(L)^2\lVert L^{-1}(p-1)\rVert_2^2$. The shift by
one is essential: the usual nonnegative chip vector is $p-1$.

Source: Guzmán and Klivans, *Chip-firing and energy minimization on M-matrices*,
[§3, (3.1), p. 3](https://arxiv.org/pdf/1403.1635v2#page=3), for the squared inverse-Laplacian norm
of a nonnegative configuration. Here that configuration is $p-1$; the adjugate clears the
denominator. -/
@[expose] public noncomputable def parkingEnergy (p : NonSink s → ℤ) : ℤ :=
  ∑ i, (((M.firingMatrix s).adjugate *ᵥ (p - 1)) i)^2

private noncomputable abbrev volt (p : cfg s) := (L M s).det • ((L M s).adjugate *ᵥ (p - 1))

private lemma volt_eq (p : cfg s) : F M s (volt M s p) = (L M s).det ^ 2 • (p - 1) := by
  change L M s *ᵥ (_ • (_ *ᵥ _)) = _
  rw [mulVec_smul, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, smul_smul, sq]

private lemma volt_fire (p z : cfg s) :
    volt M s (p - F M s z) = volt M s p - (L M s).det ^ 2 • z := by
  change _ • (_ *ᵥ (p - (L M s *ᵥ z) - 1)) = _
  rw [show p - (L M s *ᵥ z) - 1 = (p-1) - (L M s *ᵥ z) by abel,
    mulVec_sub, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, smul_sub, smul_smul, sq]

private lemma scaled_energy (p : cfg s) :
    ∑ i, (volt M s p i)^2 = (L M s).det ^ 2 * M.parkingEnergy s p := by
  rw [parkingEnergy, Finset.mul_sum]; apply sum_congr rfl; intro i _
  change ((L M s).det * _)^2 = _; ring

private lemma energy_strict (conn : M.underlying.Connected) (p z : cfg s) (park : M.IsParking s p)
    (ok : ∀ i, 0 < p i - F M s z i) (diff : z ≠ 0) :
    M.parkingEnergy s p < M.parkingEnergy s (p - F M s z) := by
  have kpos := sq_pos_of_ne_zero (det_ne M s conn)
  have non : 0 ≤ volt M s p := monotone_inverse M s conn (by
    rw [volt_eq]; intro i; change 0 ≤ (L M s).det^2 * (p i - 1)
    exact mul_nonneg kpos.le (by have := park.1 i (mem_univ _); omega))
  have le := least M s p park z ok
  have d (i : NonSink s) : volt M s (p - F M s z) i = volt M s p i - (L M s).det^2 * z i :=
    congrFun (volt_fire M s p z) i
  have inc (i : NonSink s) : volt M s p i ≤ volt M s (p - F M s z) i := by
    rw [d]; have := mul_nonpos_of_nonneg_of_nonpos kpos.le (le i); omega
  have someNeg : ∃ i, z i < 0 := by
    by_contra! none; exact diff (funext fun i => le_antisymm (le i) (none i))
  obtain ⟨j, hj⟩ := someNeg
  have strict : volt M s p j < volt M s (p-F M s z) j := by
    rw [d]; have := mul_neg_of_pos_of_neg kpos hj; omega
  have sumLt := Finset.sum_lt_sum (s := univ) (fun i _ => pow_le_pow_left₀ (non i) (inc i) 2)
    ⟨j, mem_univ _, pow_lt_pow_left₀ strict (non j) (by decide : 2 ≠ 0)⟩
  rw [scaled_energy, scaled_energy] at sumLt; exact (mul_lt_mul_iff_right₀ kpos).mp sumLt

/-- **Parking representatives uniquely minimize inverse-Laplacian energy.** Positive labels
$p$ are parking exactly when every other strictly positive configuration in the same
integer firing class has strictly greater energy. Equivalently it suffices to compare
$p-Lz$ for every nonzero admissible integer script $z$.

Source: Guzmán and Klivans,
[Theorem 4.4, p. 6, Theorem 4.6, p. 7, and Corollary 4.8, p. 8](https://arxiv.org/pdf/1403.1635v2#page=6),
for subset and integer-script superstability and the unique energy minimizer in a class of a
nonnegative-row-sum M-matrix. For this undirected reduced Laplacian, the positive labels are first
shifted down by one, and the squared inverse-Laplacian norm is scaled by the square of the
determinant. -/
public theorem isParking_iff_energy_minimizer (conn : M.underlying.Connected) (p : NonSink s → ℤ) :
    M.IsParking s p ↔ (∀ i, 0 < p i) ∧ ∀ z : NonSink s → ℤ, z ≠ 0 →
      (∀ i, 0 < p i - (M.firingMatrix s *ᵥ z) i) →
        M.parkingEnergy s p < M.parkingEnergy s (p - M.firingMatrix s *ᵥ z) := by
  constructor
  · intro h; exact ⟨fun i => h.1 i (mem_univ _), fun z nz ok => energy_strict M s conn p z h ok nz⟩
  · rintro ⟨pos, smaller⟩; obtain ⟨z, park, _⟩ := M.existsUnique_parking_script s conn p
    by_cases eq : z = 0
    · simpa [eq] using park
    have rev : p - F M s z - F M s (-z) = p := by rw [map_neg]; abel
    have valid (i : NonSink s) : 0 < (p - F M s z) i - F M s (-z) i := by
      simpa only [← Pi.sub_apply, rev] using pos i
    have h := energy_strict M s conn _ (-z) park valid (neg_ne_zero.mpr eq)
    change M.parkingEnergy s (p - F M s z) < M.parkingEnergy s (p - F M s z - F M s (-z)) at h
    rw [rev] at h; exact (h.not_gt (smaller z eq (fun i => park.1 i (mem_univ _)))).elim

end SimpleGraph.EdgeIndexedMultigraph

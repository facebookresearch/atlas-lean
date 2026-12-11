/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.ReedMuller
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic

/-!
# Punctured affine-flat parity correction over the binary field

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Construction 5.16, p. 140;
§7.5.1, Theorem 7.42, Algorithm 7.43 and Claim 7.44, pp. 245–246. Vadhan defines Reed–Muller
evaluation and treats a large-field local corrector using random lines. The binary cube
cancellation rule and its error analysis are separate results here; the large-field query count
and corruption guarantee are not claimed. -/

@[expose] public section

namespace Cslib.CodingTheory.ReedMuller.FlatParity

open Module MvPolynomial Finset
local notation "B" => ZMod 2
local notation:max "V" n:max => (Fin n → ZMod 2)
variable {k m d : ℕ}

private lemma subst_deg (f : Fin m → MvPolynomial (Fin k) B) (hf : ∀ i, (f i).totalDegree ≤ 1)
    (p : MvPolynomial (Fin m) B) : ((bind₁ f) p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  apply totalDegree_finsetSum_le; intro s hs; rw [bind₁_monomial]
  apply (totalDegree_mul ..).trans; rw [totalDegree_C, zero_add]
  apply (totalDegree_finsetProd ..).trans; apply le_trans _ (le_totalDegree hs)
  apply sum_le_sum; intro i _
  exact (totalDegree_pow ..).trans ((Nat.mul_le_mul_left _ (hf i)).trans_eq (Nat.mul_one _))

/-- **Affine substitution preserves binary code membership.**
For natural dimensions $m,k$ and cutoff $d$, restricting a word of degree at most $d$
on $\mathbb F_2^m$ along $t\mapsto x+L(t)$ gives a binary evaluation word of degree at most
$d$ on $k$ variables. Here $L$ is any linear map; injectivity is not needed for degree.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.3, Construction 5.16, p. 140,
and §7.5, p. 246; the source discusses evaluation and restriction to lines. The higher-dimensional
affine substitution is proved here for binary words. -/
theorem pullback (x : V m) (L : V k →ₗ[B] V m) {w : V m → B}
    (hw : w ∈ code B (Fin m) d) : (fun t ↦ w (x + L t)) ∈ code B (Fin k) d := by
  classical
  obtain ⟨p, hp, hw⟩ := mem_code_iff.mp hw
  let e := Pi.basisFun B (Fin k)
  let g (i : Fin m) : MvPolynomial (Fin k) B := C (x i) + ∑ j, C (L (e j) i) * X j
  have deg i : (g i).totalDegree ≤ 1 := by
    apply (totalDegree_add ..).trans (max_le (by simp) (totalDegree_finsetSum_le ?_))
    intro j _; exact (totalDegree_mul ..).trans (by simp)
  have ev (t : V k) (i : Fin m) : aeval t (g i) = (x + L t) i := by
    have h := congrArg (fun v ↦ L v i) (e.sum_repr t)
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e,
      Pi.basisFun_repr] at h
    simp [g, aeval_eq_eval, ← h, mul_comm, e]
  refine mem_code_iff.mpr ⟨bind₁ g p, (subst_deg g deg p).trans hp, fun t ↦ ?_⟩
  rw [← hw, ← aeval_eq_eval, aeval_bind₁]; simp_rw [ev]; rfl

/-- **Low degree has zero sum over a binary parameter cube.**
Let $k$ be the number of binary variables. For a polynomial of total degree strictly below
$k$, each monomial misses a variable. Summing over that variable doubles the contribution,
which is zero in the field. This argument does not assume a reduced polynomial representative.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.3, Construction 5.16, p. 140;
this parity identity is proved here, not the field-size-dependent distance statement of
Proposition 5.17. -/
theorem cube_sum (p : MvPolynomial (Fin k) B) (hp : p.totalDegree < k) :
    (∑ t : V k, eval t p) = 0 := by
  classical
  conv_lhs => enter [2, t]; rw [p.as_sum, map_sum]
  rw [sum_comm]; apply sum_eq_zero; intro s hs
  have small : s.support.card < k := lt_of_le_of_lt (calc
    s.support.card = ∑ _i ∈ s.support, 1 := by simp
    _ ≤ s.sum (fun _ v ↦ v) := sum_le_sum fun i hi ↦
        Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
    _ ≤ p.totalDegree := le_totalDegree hs) hp
  obtain ⟨i, hi⟩ : ∃ i, i ∉ s.support := by
    by_contra! all; have eq : s.support = univ := eq_univ_of_forall all; simp [eq] at small
  simp_rw [eval_monomial, Finsupp.prod_pow, ← mul_sum, ← Fintype.prod_sum (fun i (b : B) ↦ b ^ s i)]
  have zero : (∑ b : B, b ^ s i) = 0 := by
    have h₂ : (2 : B) = 0 := by decide
    simpa [Finsupp.notMem_support_iff.mp hi, ZMod.card] using h₂
  rw [prod_eq_zero (mem_univ i) zero, mul_zero]

/-- **Frame for an injective binary flat.**
The ordered directions of a $k$-dimensional flat in dimension $m$ are encoded by an
injective linear map from the whole parameter cube. This type excludes collapsed flats.
The sampling law below is uniform on all such maps, not independent sampling of the queries.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.5, Algorithm 7.43, p. 246;
this binary injective-frame sample space differs from sampling a direction for a large-field line.
-/
abbrev Frame (k m : ℕ) := {L : V k →ₗ[B] V m // Function.Injective L}
noncomputable instance : Fintype (Frame k m) := Fintype.ofInjective
  (fun (L : Frame k m) ↦ (L.val : V k → V m)) (fun _ _ h ↦ Subtype.ext (LinearMap.ext (congrFun h)))

/-- **Read the punctured flat and add its bits.**
For binary target $x$ in dimension $m$, frame $L$ of dimension $k$, and received function
$y$, sum the values $y(x+L(t))$ over nonzero parameter vectors. The received value at the
target is not used, and the distinct query count is $2^k-1$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.5, Algorithm 7.43, p. 246;
this binary punctured-flat parity rule does not interpolate a polynomial on a line. -/
def decode (x : V m) (L : Frame k m) (y : V m → B) := ∑ t ∈ univ.erase 0, y (x + L.val t)

/-- **Exact query count and parity of the queried errors.**
On an injective $k$-flat through $x$, let $w$ be a binary codeword of degree at most $d<k$.
For arbitrary received bits $y$, the returned bit differs from $w(x)$ by the number of
queried disagreements reduced modulo two. Thus zero, two or any even number of queried
errors cancel. Taking $k=d+1$ costs $2^{d+1}-1$ distinct queries, all away from $x$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.5, Theorem 7.42 and Algorithm 7.43, pp. 245–246;
the source uses large-field line decoding. This exact binary parity criterion is derived here. -/
theorem parity (x : V m) (L : Frame k m) (w y : V m → B) (hw : w ∈ code B (Fin m) d) (hd : d < k) :
    let T := (univ : Finset (V k)).erase 0; let site := fun t ↦ x + L.val t
    (T.image site).card = 2 ^ k - 1 ∧ x ∉ T.image site ∧
    decode x L y = w x + ((T.filter fun t ↦ y (site t) ≠ w (site t)).card : B) := by
  intro T site
  have inj : Function.Injective site := fun _ _ h ↦ L.property (add_left_cancel h)
  have cT : T.card = 2 ^ k - 1 := by simp [T, card_erase_of_mem, ZMod.card]
  refine ⟨(card_image_of_injective _ inj).trans cT, ?_, ?_⟩
  · rintro h; obtain ⟨t, ht, e⟩ := mem_image.mp h
    exact (mem_erase.mp ht).1 (inj (e.trans (by simp [site])))
  · obtain ⟨p, hp, h⟩ := mem_code_iff.mp (pullback x L.val hw)
    have eq := cube_sum p (hp.trans_lt hd); simp_rw [h] at eq
    have hsum := (sum_erase_add univ (fun t ↦ w (site t)) (mem_univ 0)).trans eq
    have clean : (∑ t ∈ T, w (site t)) = w x := by
      simp only [site, map_zero, add_zero] at hsum
      exact (add_eq_zero_iff_eq_neg.mp hsum).trans (CharTwo.neg_eq _)
    have bit : ∀ a b : B, a = b + (if a ≠ b then 1 else 0) := by decide
    change (∑ t ∈ T, y (site t)) = _
    calc _ = ∑ t ∈ T, (w (site t) + (if y (site t) ≠ w (site t) then 1 else 0)) :=
           sum_congr rfl fun _ _ ↦ bit ..
         _ = _ := by rw [sum_add_distrib, clean, ← sum_filter]; simp

/-- **Frames exist throughout the repair range.**
Whenever $k\le m$, a coordinate inclusion gives an injective binary $k$-frame in dimension
$m$. Thus uniform choice from the finite frame set genuinely defines a probability law,
not an average on an empty set. Zero padding also works for a zero-dimensional domain.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.5, Algorithm 7.43, p. 246;
existence for this ordered binary-frame experiment is checked here rather than attributed to the
line sampler. -/
theorem exists_frame (h : k ≤ m) : Nonempty (Frame k m) := by
  let L : V k →ₗ[B] V m := LinearMap.pi fun i ↦ if e : i.val < k then
    (LinearMap.proj ⟨i.val, e⟩ : (V k) →ₗ[B] B) else 0
  refine ⟨L, fun a b eq ↦ funext fun j ↦ ?_⟩
  simpa [L, j.isLt] using congrFun eq (j.castLE h)

private lemma to_one {v : V m} (hv : v ≠ 0) : ∃ g : V m ≃ₗ[B] V m, g v = 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have vi : v i = 1 := (by decide : ∀ a : B, a ≠ 0 → a = 1) _ hi
  let s : V m := 1 - v
  let T : V m →ₗ[B] V m := LinearMap.id + (LinearMap.proj i).smulRight s
  have eq (a : V m) : T a = a + a i • s := rfl
  have coord (a : V m) : T a i = a i := by simp [eq, s, Pi.smul_apply, vi]
  have twice (a : V m) : T (T a) = a := by
    rw [eq (T a), coord, eq, add_assoc]; funext j; simp [CharTwo.add_self_eq_zero]
  exact ⟨LinearEquiv.ofInvolutive T twice, show T v = 1 by rw [eq, vi, one_smul]; dsimp [s]; abel⟩

private def move (g : V m ≃ₗ[B] V m) : Frame k m ≃ Frame k m where
  toFun L := ⟨g.toLinearMap.comp L.val, g.injective.comp L.property⟩
  invFun L := ⟨g.symm.toLinearMap.comp L.val, g.symm.injective.comp L.property⟩
  left_inv L := Subtype.ext (LinearMap.ext fun t ↦ g.symm_apply_apply (L.val t))
  right_inv L := Subtype.ext (LinearMap.ext fun t ↦ g.apply_symm_apply (L.val t))

/-- **Uniform marginal at every punctured parameter.**
For nonzero $t\in\mathbb F_2^k$ and any site $y\ne x$ in dimension $m$, count all injective
frames with $x+L(t)=y$. Their number times $2^m-1$ is exactly the frame count. For
$k\le m$ this yields mass $1/(2^m-1)$ under uniform choice. The equality comes from
linear changes of ambient coordinates acting transitively on nonzero displacements.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.5, Claim 7.44, p. 246;
its fixed line parameter is uniform on the whole domain for unrestricted direction. Here injective
binary frames give uniformity on the domain with the target removed. -/
theorem marginal (x y : V m) (hy : y ≠ x) (t : V k) (ht : t ≠ 0) :
    (univ.filter fun L : Frame k m ↦ x + L.val t = y).card * (2 ^ m - 1) =
      Fintype.card (Frame k m) := by
  classical
  let f (L : Frame k m) := x + L.val t
  have same (z : V m) (hz : z ≠ x) :
      (univ.filter fun L ↦ f L = z).card = (univ.filter fun L ↦ f L = y).card := by
    obtain ⟨g, hg⟩ := to_one (sub_ne_zero.mpr hz); obtain ⟨h, hh⟩ := to_one (sub_ne_zero.mpr hy)
    let e := g.trans h.symm
    have ezy : e (z - x) = y - x := by change h.symm (g _) = _; rw [hg, ← hh, h.symm_apply_apply]
    have iff (L : Frame k m) : f L = z ↔ f (move e L) = y := by
      change x + L.val t = z ↔ x + e (L.val t) = y
      rw [add_comm x, ← eq_sub_iff_add_eq, add_comm x, ← eq_sub_iff_add_eq,
        ← ezy, e.injective.eq_iff]
    simp only [← Fintype.card_subtype]; exact Fintype.card_congr ((move e).subtypeEquiv iff)
  have maps : ∀ L ∈ univ, f L ∈ univ.erase x := by
    intro L _; apply mem_erase.mpr; refine ⟨fun e ↦ ht (L.property ?_), mem_univ _⟩
    rw [map_zero]; exact add_eq_left.mp e
  have h := card_eq_sum_card_fiberwise (f := f) maps
  rw [sum_const_nat (fun z hz ↦ same z (mem_erase.mp hz).1), card_univ] at h
  simpa [card_erase_of_mem, ZMod.card, mul_comm, f] using h.symm

/-- **Exact mean number of corrupted queries on a uniform frame.**
Fix a binary target $x$ and a finite set $E$ of corrupt sites excluding $x$. Summing the
number of queried sites in $E$ over all ordered injective frames and multiplying by the
punctured ambient size gives $(2^k-1)|E|$ times the frame count. This counts incidences;
no independence among the queries is needed. For $0<k\le m$ both denominators are positive.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.5, Claim 7.44, p. 246; the expectation here is for punctured binary flats rather than unrestricted lines. -/
theorem incidence (x : V m) (E : Finset (V m)) (hx : x ∉ E) (k : ℕ) :
    let T := (univ : Finset (V k)).erase 0
    (∑ L : Frame k m, (T.filter fun t ↦ x + L.val t ∈ E).card) * (2 ^ m - 1) =
      T.card * E.card * Fintype.card (Frame k m) := by
  intro T
  have per (t : V k) (ht : t ∈ T) : (univ.filter fun L : Frame k m ↦ x + L.val t ∈ E).card *
      (2 ^ m - 1) = E.card * Fintype.card (Frame k m) := by
    let f (L : Frame k m) := x + L.val t; let A := univ.filter fun L ↦ f L ∈ E
    have eq := card_eq_sum_card_fiberwise (s := A) (t := E) (f := f)
      (fun l hl ↦ (mem_filter.mp hl).2)
    change A.card * _ = _; rw [eq, sum_mul]; apply sum_const_nat; intro y hy
    have same : A.filter (fun L ↦ f L = y) = univ.filter (fun L ↦ f L = y) := by
      ext; simp [A]; aesop
    rw [same]; exact marginal x y (fun e ↦ hx (e ▸ hy)) t (mem_erase.mp ht).1
  conv_lhs => enter [1, 2, L]; rw [card_filter]
  rw [sum_comm, sum_mul]
  apply (sum_const_nat (m := E.card * Fintype.card (Frame k m)) ?_).trans (by ring)
  intro t ht; rw [← card_filter]; exact per t ht

/-- **Failure iff an odd number of queried positions disagree.**
For a codeword of degree at most $d<k$ and an arbitrary received word on the binary
$m$-cube, only discrepancies outside the target matter. On any specified injective frame
the estimate is wrong exactly when the number of corrupted nonzero offsets is odd.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.5, Algorithm 7.43 and Claim 7.44, p. 246;
this exact failure criterion is for binary flat parity, not line interpolation. -/
theorem odd_failure (x : V m) (L : Frame k m) (w y : V m → B) (hw : w ∈ code B (Fin m) d)
    (hd : d < k) : let E := (univ.erase x).filter (fun z ↦ y z ≠ w z)
    decode x L y ≠ w x ↔ Odd (((univ.erase 0).filter fun t ↦ x + L.val t ∈ E).card) := by
  intro E
  have eq : (univ.erase 0).filter (fun t ↦ x + L.val t ∈ E) =
      (univ.erase 0).filter (fun t ↦ y (x + L.val t) ≠ w (x + L.val t)) := by
    apply filter_congr; intro t ht
    have ne : x + L.val t ≠ x := fun h ↦
      (mem_erase.mp ht).1 (L.property (by simpa using add_eq_left.mp h))
    simp [E, ne]
  rw [eq, (parity x L w y hw hd).2.2]
  simp only [ne_eq, add_eq_left, ZMod.natCast_eq_zero_iff, Nat.odd_iff]; omega

/-- **Failure probability on the uniform injective frame.**
For $d<k\le m$, let $E$ be the number of errors away from the target, $N=2^m-1$ the
punctured domain size, and $Q=2^k-1$ the distinct query count. With all ordered frames
equally likely the failure probability is at most $QE/N$. The lower bound on success
exceeds $2/3$ whenever $3QE<N$. Equality in the incidence bound need not imply equality
for failure: a query with an even number of errors still succeeds.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.5, Theorem 7.42, p. 245
and Algorithm 7.43/Claim 7.44, p. 246; the theorem there uses $q\ge36$ and $d\le q/9$, and the
claim bounds line-interpolation error. The binary punctured-domain rate and bound below are local.
-/
theorem reliability (x : V m) (w y : V m → B) (hw : w ∈ code B (Fin m) d) (hd : d < k)
    (hm : k ≤ m) : let E := (univ.erase x).filter (fun z ↦ y z ≠ w z)
    let N : ℕ := 2 ^ m - 1; let Q : ℕ := 2 ^ k - 1; let f := Fintype.card (Frame k m)
    let b := (univ.filter (fun L : Frame k m ↦ decode x L y ≠ w x)).card
    (b : ℚ) / f ≤ ((Q * E.card : ℕ) : ℚ) / N ∧
    (3 * Q * E.card < N → (2 / 3 : ℚ) < 1 - (b : ℚ) / f) := by
  intro E N Q f b
  let T := (univ : Finset (V k)).erase 0
  let hits (L : Frame k m) := (T.filter fun t ↦ x + L.val t ∈ E).card
  have hx : x ∉ E := by simp [E]
  have h := incidence x E hx k
  change (∑ L, hits L) * N = T.card * E.card * f at h
  have eq : T.card = Q := by simp [T, Q, card_erase_of_mem, ZMod.card]
  rw [eq] at h
  have bnd : b ≤ ∑ L, hits L := by
    dsimp only [b]; rw [card_filter]; apply sum_le_sum; intro L _; split_ifs with bad
    · have o := (odd_failure x L w y hw hd).mp bad
      change Odd (hits L) at o; rw [Nat.odd_iff] at o; omega
    · exact Nat.zero_le _
  let := exists_frame hm
  have hf : (0 : ℚ) < f := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Frame k m))
  have hN : (0 : ℚ) < N := by
    exact_mod_cast Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega : m ≠ 0) (by decide : 1 < 2))
  have frac : (b : ℚ) / f ≤ ((Q * E.card : ℕ) : ℚ) / N := (div_le_div_iff₀ hf hN).mpr (by
    exact_mod_cast (Nat.mul_le_mul_right N bnd).trans_eq h)
  refine ⟨frac, fun small ↦ ?_⟩
  have H : ((Q * E.card : ℕ) : ℚ) / N < 1 / 3 := (div_lt_div_iff₀ hN (by norm_num)).mpr (by
    rw [one_mul]; exact_mod_cast (show (Q * E.card) * 3 < N by linarith only [small]))
  linarith

/-- **Sharp failure count for one corrupt site away from the target.**
For an order-$d$ binary codeword with $d<k$, suppose at most one site outside $x$ is
corrupt. A frame then meets at most one error, so the incidence estimate is an equality
for failures. One off-target error has failure probability $(2^k-1)/(2^m-1)$ when
$k\le m$; damage to the target itself has no effect on this calculation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.5, Claim 7.44, p. 246;
the sharp single-error law is for the binary frame sampler derived here and is not its
line-decoding bound. -/
theorem one_error (x : V m) (w y : V m → B) (hw : w ∈ code B (Fin m) d) (hd : d < k) :
    let E := (univ.erase x).filter (fun z ↦ y z ≠ w z)
    E.card ≤ 1 → (univ.filter (fun L : Frame k m ↦ decode x L y ≠ w x)).card * (2 ^ m - 1) =
      (2 ^ k - 1) * E.card * Fintype.card (Frame k m) := by
  intro E small; let T := (univ : Finset (V k)).erase 0
  let hits (L : Frame k m) := T.filter (fun t ↦ x + L.val t ∈ E)
  have h := incidence x E (by simp [E]) k
  change (∑ L, (hits L).card) * _ = T.card * _ * _ at h
  rw [show T.card = 2 ^ k - 1 by simp [T, card_erase_of_mem, ZMod.card]] at h
  rw [← h, card_filter]; congr 1; apply sum_congr rfl; intro L _
  have le : (hits L).card ≤ E.card := card_le_card_of_injOn (fun t ↦ x + L.val t)
    (fun _ ht ↦ (mem_filter.mp ht).2) (fun _ _ _ _ eq ↦ L.property (add_left_cancel eq))
  have eq := odd_failure x L w y hw hd
  change (decode x L y ≠ w x) ↔ Odd (hits L).card at eq
  simp only [eq, Nat.odd_iff]; split_ifs <;> omega

/-- **The strict degree threshold cannot be relaxed.**
In a binary parameter cube of any natural dimension $k$, the product of all coordinate
variables has degree at most $k$ and its evaluation has total parity one: only the point
with every bit equal to one contributes. Hence reaching the flat dimension can destroy
the parity check even with no corruption and the identity parametrization.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.3, Construction 5.16, p. 140;
this binary boundary witness distinguishes the local flat test from the source's large-field line
method. -/
theorem threshold (k : ℕ) : let p : MvPolynomial (Fin k) B := ∏ j, X j
    p.totalDegree ≤ k ∧ (∑ t : V k, eval t p) = 1 := by
  intro p; constructor
  · exact (totalDegree_finsetProd ..).trans_eq (by simp)
  · change (∑ t : V k, eval t (∏ j, X j)) = 1; simp only [map_prod, eval_X]
    rw [← Fintype.prod_sum (fun (_ : Fin k) (b : B) ↦ b)]
    have small : (∑ b : B, b) = 1 := by decide
    simp only [small, prod_const_one]

end Cslib.CodingTheory.ReedMuller.FlatParity

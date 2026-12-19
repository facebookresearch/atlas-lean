/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
# Coordinate means and interactions under independent walks

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.2.2, Definitions 4.31–4.32 and Lemma 4.33, pp. 106–107. The book gives the tensor walk and an
overall spectral expansion parameter. The separate mean-square estimates by interaction type and
examples distinguishing these factors are proved here; no independence of successive states is
asserted.
-/

public section

namespace MathlibExt.Combinatorics.TensorInteraction

open Finset Matrix
open scoped Kronecker

variable {I J : Type*} [Fintype I] [Fintype J]

/-- **Squared counting norm.** Sum the squares of the coordinates of any real observable on a
finite set. For the uniform probability norm both sides of a contraction inequality would be
divided by the same cardinality.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.2.2, Lemma 4.33, pp. 107–109, uses Euclidean contraction. Here we write its squared form to
track the individual variances. -/
@[expose] def energy (x : I → ℝ) : ℝ := ∑ i, x i ^ 2

/-- **Both marginal sums vanish.** A real array on two finite coordinate sets is a pure
interaction when its sum along every row and every column is zero, not just its total sum.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.2.2, pp. 107–109, separates a cloud marginal and its residual. Here the interaction removes
both one-coordinate components. -/
@[expose] def Mixed (x : I × J → ℝ) := (∀ i, ∑ j, x (i, j) = 0) ∧ ∀ j, ∑ i, x (i, j) = 0

/-- **Row mean, column mean and residual of a centered array.**
For real $x$ on two nonempty finite sets, let $r_i$ be the row average and $c_j$ the column
average. Return $r,c$ and $h_{ij}=x_{ij}-r_i-c_j$. When the whole array has zero mean,
$h$ has zero row and column sums. No initial product structure of the observable is required.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.2.2, Lemma 4.33 and proof, pp. 107–109. The symmetric three-part decomposition here
distinguishes both main effects from their interaction. -/
@[expose] noncomputable def parts (x : I × J → ℝ) : (I → ℝ) × (J → ℝ) × (I × J → ℝ) :=
  let r i := (∑ j, x (i, j)) / Fintype.card J
  let c j := (∑ i, x (i, j)) / Fintype.card I
  (r, c, fun p ↦ x p - r p.1 - c p.2)

private lemma en {A : Type*} [Fintype A] (f : A → ℝ) : 0 ≤ energy f :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

private abbrev lift₁ (r : I → ℝ) := fun p : I × J ↦ r p.1
private abbrev lift₂ (c : J → ℝ) := fun p : I × J ↦ c p.2
private abbrev assemble (r : I → ℝ) (c : J → ℝ) (h : I × J → ℝ) := lift₁ r + lift₂ c + h

private lemma norm_split (r : I → ℝ) (c : J → ℝ) (h : I × J → ℝ) (hc : ∑ j, c j = 0)
    (hh : Mixed h) : energy (assemble r c h) = Fintype.card J * energy r +
      Fintype.card I * energy c + energy h := by
  have ch : (∑ i, ∑ j, c j * h (i, j)) = 0 := by rw [sum_comm]; simp [← mul_sum, hh.2]
  have ex (a b d : ℝ) : (a + b + d) ^ 2 = a ^ 2 + b ^ 2 + d ^ 2 + 2 * (a * b + b * d + a * d) := by
    ring
  simp only [energy, Fintype.sum_prod_type, Pi.add_apply, lift₁, lift₂, ex, sum_add_distrib,
    sum_const, card_univ, nsmul_eq_mul, ← mul_sum, hc, hh.1, mul_zero, ch]; ring

/-- **Orthogonal sum of the three squared norms.**
For a globally centered real array on nonempty finite sets of sizes $m,n$, its two coordinate
means have sum zero, its residual is a pure interaction and it reconstructs pointwise. The
squared counting norm is $n\|r\|^2+m\|c\|^2+\|h\|^2$, with no covariance terms.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.2.2, Lemma 4.33, pp. 107–109. This identity separates the two coordinate means and the
doubly centered fluctuation rather than just one cloud split. -/
theorem decomposition [Nonempty I] [Nonempty J] (x : I × J → ℝ) (hx : ∑ p, x p = 0) :
    let (r, c, h) := parts x
    (∑ i, r i) = 0 ∧ (∑ j, c j) = 0 ∧ Mixed h ∧ (∀ i j, x (i, j) = r i + c j + h (i, j)) ∧
      energy x = Fintype.card J * energy r + Fintype.card I * energy c + energy h := by
  let r := (parts x).1; let c := (parts x).2.1; let h := (parts x).2.2
  have rc : (∑ i, r i) = 0 := by simp [r, parts, ← sum_div, ← Fintype.sum_prod_type, hx]
  have cc : (∑ j, c j) = 0 := by
    simp only [c, parts, ← sum_div]; rw [sum_comm, ← Fintype.sum_prod_type, hx, zero_div]
  have hi : (Fintype.card I : ℝ) ≠ 0 := by positivity
  have hj : (Fintype.card J : ℝ) ≠ 0 := by positivity
  have hm : Mixed h := by
    constructor
    · intro i; change ∑ j, (x (i, j) - r i - c j) = 0
      rw [sum_sub_distrib, sum_sub_distrib, cc, sum_const, card_univ, nsmul_eq_mul]
      dsimp [r, parts]; field_simp; ring
    · intro j; change ∑ i, (x (i, j) - r i - c j) = 0
      rw [sum_sub_distrib, sum_sub_distrib, rc, sum_const, card_univ, nsmul_eq_mul]
      dsimp [c, parts]; field_simp; ring
  have base : assemble r c h = x := by ext p; change r _ + c _ + (x p - r _ - c _) = _; ring
  exact ⟨rc, cc, hm, fun i j ↦ (congrFun base (i, j)).symm,
    (congrArg energy base).symm.trans (norm_split r c h cc hm)⟩

variable [DecidableEq I] [DecidableEq J]
private abbrev DS (P : Matrix I I ℝ) := P ∈ doublyStochastic ℝ I

/-- **Euclidean bound on centered observables.** A nonnegative $a$ bounds the squared counting
norm ratio by $a^2$ for every real observable whose coordinates sum to zero. The matrix acts
on observables by rows averaging future values; using row distributions instead transposes it.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.2.2, Lemma 4.33, pp. 107–109. The bound is singular contraction, not a directed eigenvalue
bound. -/
@[expose] def Bound (P : Matrix I I ℝ) (a : ℝ) := 0 ≤ a ∧
  ∀ x : I → ℝ, ∑ i, x i = 0 → energy (P *ᵥ x) ≤ a ^ 2 * energy x

private abbrev right (Q : Matrix J J ℝ) (x : I × J → ℝ) := fun p : I × J ↦
  (Q *ᵥ fun j ↦ x (p.1, j)) p.2
private abbrev left (P : Matrix I I ℝ) (x : I × J → ℝ) := fun p : I × J ↦
  (P *ᵥ fun i ↦ x (i, p.2)) p.1

omit [DecidableEq I] [DecidableEq J] in
private lemma action (P : Matrix I I ℝ) (Q : Matrix J J ℝ) (x : I × J → ℝ) :
    (P ⊗ₖ Q) *ᵥ x = left P (right Q x) := by
  funext ⟨i, j⟩; simp only [mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply,
    left, right, mul_sum, mul_assoc]

omit [DecidableEq I] in
private lemma right_pres (Q : Matrix J J ℝ) (hQ : DS Q) (x : I × J → ℝ) (h : Mixed x) :
    Mixed (right Q x) := by
  constructor
  · intro i; exact (sum_mulVec_of_mem_doublyStochastic hQ).trans (h.1 i)
  · intro j; simp only [right, mulVec, dotProduct]; rw [sum_comm]; simp [← mul_sum, h.2]

omit [DecidableEq J] in
private lemma left_pres (P : Matrix I I ℝ) (hP : DS P) (x : I × J → ℝ) (h : Mixed x) :
    Mixed (left P x) := by
  constructor
  · intro i; simp only [left, mulVec, dotProduct]; rw [sum_comm]; simp [← mul_sum, h.1]
  · intro j; exact (sum_mulVec_of_mem_doublyStochastic hP).trans (h.2 j)

private lemma mixed_once (P : Matrix I I ℝ) (Q : Matrix J J ℝ) (hP : DS P) (hQ : DS Q)
    {a b : ℝ} (ha : Bound P a) (hb : Bound Q b) (x : I × J → ℝ) (h : Mixed x) :
    Mixed ((P ⊗ₖ Q) *ᵥ x) ∧ energy ((P ⊗ₖ Q) *ᵥ x) ≤ (a * b) ^ 2 * energy x := by
  rw [action]; let y := right Q x
  have hy := right_pres Q hQ x h
  have eQ := sum_le_sum (s := univ) fun i _ ↦ hb.2 (fun j ↦ x (i, j)) (h.1 i)
  have eP := sum_le_sum (s := univ) fun j _ ↦ ha.2 (fun i ↦ y (i, j)) (hy.2 j)
  have norm (f : I × J → ℝ) : energy f = ∑ j, ∑ i, f (i, j) ^ 2 := by
    rw [energy, Fintype.sum_prod_type, sum_comm]
  have h1 : energy y ≤ b ^ 2 * energy x := by
    simpa only [energy, Fintype.sum_prod_type, y, right, ← mul_sum] using eQ
  have h2 : energy (left P y) ≤ a ^ 2 * energy y := by
    rw [norm, norm]; simpa only [energy, left, ← mul_sum] using eP
  refine ⟨left_pres P hP y hy, h2.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left h1 (sq_nonneg a)).trans_eq (by ring)

/-- **Iterated product-rate contraction on pure interactions.**
For finite coordinate sets with decidable equality, let $P,Q$ be doubly stochastic real row
kernels, with mean-zero Euclidean bounds $a,b$. Every doubly centered real array stays doubly
centered for $t$ independent synchronous steps, and its squared norm contracts by at most
$(ab)^{2t}$. The array need not be a decomposable tensor; neither kernel need be reversible.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.2.2, Definitions 4.31–32 and Lemma 4.33, pp. 106–109, give the product walk and its full
gap. The iterated product factor on this smaller invariant space is established here as a
separate bound. -/
theorem mixed_steps (P : Matrix I I ℝ) (Q : Matrix J J ℝ) (hP : P ∈ doublyStochastic ℝ I)
    (hQ : Q ∈ doublyStochastic ℝ J) {a b : ℝ} (ha : Bound P a) (hb : Bound Q b)
    (t : ℕ) (x : I × J → ℝ) (hx : Mixed x) :
    Mixed ((P ⊗ₖ Q) ^ t *ᵥ x) ∧ energy ((P ⊗ₖ Q) ^ t *ᵥ x) ≤ (a * b) ^ (2 * t) * energy x := by
  induction t with
  | zero => simpa using And.intro hx (le_refl (energy x))
  | succ t ih =>
    rw [pow_succ', ← mulVec_mulVec]
    obtain ⟨hm, he⟩ := mixed_once P Q hP hQ ha hb _ ih.1
    exact ⟨hm, he.trans ((mul_le_mul_of_nonneg_left ih.2 (sq_nonneg _)).trans_eq (by
      rw [Nat.mul_succ, pow_add]; ring))⟩

private lemma lifts (P : Matrix I I ℝ) (Q : Matrix J J ℝ) (hP : DS P) (hQ : DS Q)
    (r : I → ℝ) (c : J → ℝ) : (P ⊗ₖ Q) *ᵥ lift₁ r = lift₁ (P *ᵥ r) ∧
      (P ⊗ₖ Q) *ᵥ lift₂ c = lift₂ (Q *ᵥ c) := by
  constructor <;> rw [action] <;> funext ⟨i, j⟩ <;> simp only [left, right, lift₁, lift₂, mulVec,
    dotProduct, ← sum_mul, sum_row_of_mem_doublyStochastic hP,
    sum_row_of_mem_doublyStochastic hQ, one_mul]

private lemma powered (P : Matrix I I ℝ) (hP : DS P) {a : ℝ} (ha : Bound P a) (t : ℕ) :
    Bound (P ^ t) (a ^ t) := by
  refine ⟨pow_nonneg ha.1 _, fun x hx ↦ ?_⟩
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', ← mulVec_mulVec]
    have d := (doublyStochastic ℝ I).pow_mem hP t
    have h := ha.2 _ ((sum_mulVec_of_mem_doublyStochastic d).trans hx)
    convert h.trans (mul_le_mul_of_nonneg_left ih (sq_nonneg a)) using 1; rw [pow_succ]; ring

/-- **Three separate rates for an arbitrary centered observable.**
For nonempty finite coordinate sets with decidable equality and doubly stochastic $P,Q$ with
centered norm bounds $a,b$, let $x$ be globally centered. After $t$ simultaneous steps the
coordinate means evolve by $P^t$ and $Q^t$; the residual evolves by their tensor walk. Their
squared energy contributions are bounded separately with coefficients $a^{2t}$, $b^{2t}$ and
$(ab)^{2t}$, retaining the actual initial sizes of the three sectors.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.2.2, Lemma 4.33, pp. 107–109, gives one whole-space contraction bound. The energy estimate
here keeps the separate coordinate and interaction rates. -/
theorem sector_rates [Nonempty I] [Nonempty J] (P : Matrix I I ℝ) (Q : Matrix J J ℝ)
    (hP : P ∈ doublyStochastic ℝ I) (hQ : Q ∈ doublyStochastic ℝ J) {a b : ℝ}
    (ha : Bound P a) (hb : Bound Q b) (t : ℕ) (x : I × J → ℝ) (hx : ∑ p, x p = 0) :
    let (r, c, h) := parts x
    energy ((P ⊗ₖ Q) ^ t *ᵥ x) ≤ Fintype.card J * (a ^ t) ^ 2 * energy r +
      Fintype.card I * (b ^ t) ^ 2 * energy c + (a * b) ^ (2 * t) * energy h := by
  obtain ⟨hr, hc, hm, ex, _⟩ := decomposition x hx
  let r := (parts x).1; let c := (parts x).2.1; let h := (parts x).2.2
  let M := (P ⊗ₖ Q) ^ t
  have eq : M = (P ^ t) ⊗ₖ (Q ^ t) := by
    dsimp only [M]; induction t with
    | zero => simp
    | succ t ih => rw [pow_succ, ih, pow_succ P, pow_succ Q, mul_kronecker_mul]
  have hp := (doublyStochastic ℝ I).pow_mem hP t
  have hq := (doublyStochastic ℝ J).pow_mem hQ t
  obtain ⟨e1, e2⟩ := lifts _ _ hp hq r c
  rw [← eq] at e1 e2
  have recon : x = assemble r c h := by funext p; exact ex p.1 p.2
  have es : M *ᵥ x = assemble (P ^ t *ᵥ r) (Q ^ t *ᵥ c) (M *ᵥ h) := by
    conv_lhs => rw [recon]; simp only [assemble, mulVec_add, e1, e2]
  obtain ⟨hm', hi⟩ := mixed_steps P Q hP hQ ha hb t h hm
  change energy (M *ᵥ x) ≤ _
  rw [es, norm_split (P ^ t *ᵥ r) (Q ^ t *ᵥ c) (M *ᵥ h)
    ((sum_mulVec_of_mem_doublyStochastic hq).trans hc) hm']
  have one := mul_le_mul_of_nonneg_left ((powered P hP ha t).2 r hr)
    (Nat.cast_nonneg (Fintype.card J))
  have two := mul_le_mul_of_nonneg_left ((powered Q hQ hb t).2 c hc)
    (Nat.cast_nonneg (Fintype.card I))
  exact (add_le_add (add_le_add one two) hi).trans_eq (by simp [r, c, h, parts, mul_assoc])

/-- **Optimal centered Euclidean contraction factor.** The infimum ranges over nonnegative
absolute norm bounds for all real zero-sum inputs, not over absolute eigenvalues. The zero
dimensional centered space consequently has factor zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.2.2, Lemma 4.33, p. 107, uses the normalized walk. Here the optimal observable bound is
defined so equality is not claimed for loose input estimates. -/
noncomputable def factor (P : Matrix I I ℝ) : ℝ := sInf {a | Bound P a}

omit [DecidableEq I] in
private lemma least {P : Matrix I I ℝ} (existsB : ∃ c, Bound P c) :
    IsLeast {a | Bound P a} (factor P) := by
  let S := {a | Bound P a}
  have lower : BddBelow S := ⟨0, fun _ h ↦ h.1⟩
  have cl : IsClosed S := by
    have eq : S = Set.Ici 0 ∩ ⋂ x : I → ℝ, ⋂ (_ : ∑ i, x i = 0),
        {a : ℝ | energy (P *ᵥ x) ≤ a ^ 2 * energy x} := by ext; simp [S, Bound]
    rw [eq]; exact isClosed_Ici.inter (isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦
      isClosed_le continuous_const (by fun_prop))
  exact ⟨cl.csInf_mem existsB lower, fun c hc ↦ csInf_le lower hc⟩

private lemma unit_bound (P : Matrix I I ℝ) (hp : DS P) : Bound P 1 := by
  refine ⟨zero_le_one, fun x _ ↦ ?_⟩
  have jensen (i : I) : ((P *ᵥ x) i) ^ 2 ≤ ∑ j, P i j * (x j) ^ 2 := by
    let m := (P *ᵥ x) i
    have h := sum_nonneg (s := univ) fun j _ ↦ mul_nonneg (hp.1 i j) (sq_nonneg (x j - m))
    have iden j : P i j * (x j - m) ^ 2 =
        P i j * (x j) ^ 2 - 2 * m * (P i j * x j) + P i j * m ^ 2 := by ring
    simp only [iden, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul,
      sum_row_of_mem_doublyStochastic hp] at h
    change _ - 2 * m * m + 1 * m ^ 2 ≥ 0 at h; change m ^ 2 ≤ _; linarith
  calc energy (P *ᵥ x) ≤ _ := sum_le_sum (s := univ) fun i _ ↦ jensen i
       _ = _ := by rw [sum_comm]; simp [energy, ← sum_mul, sum_col_of_mem_doublyStochastic hp]

/-- **Sharp full product factor.** On two nonempty finite sets with decidable equality and
doubly stochastic real kernels, the least centered Euclidean norm bound for the independent
product equals the larger of the two least factor bounds. Each lower bound is forced by
lifting a one-coordinate observable; the product of the factors applies only to pure interactions.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.2.2, Lemma 4.33 and proof, pp. 107–109, give a minimum-gap guarantee. The equality here
concerns the two optimal parameters, using lifts. -/
theorem sharp_factor [Nonempty I] [Nonempty J] (P : Matrix I I ℝ) (Q : Matrix J J ℝ)
    (hP : P ∈ doublyStochastic ℝ I) (hQ : Q ∈ doublyStochastic ℝ J) :
    factor (P ⊗ₖ Q) = max (factor P) (factor Q) := by
  let a := factor P; let b := factor Q; let m := max a b
  have hp := least ⟨1, unit_bound P hP⟩; have hq := least ⟨1, unit_bound Q hQ⟩
  have ha : Bound P a := hp.1; have hb : Bound Q b := hq.1
  have hb1 : b ≤ 1 := hq.2 (unit_bound Q hQ)
  have hm : 0 ≤ m := ha.1.trans (le_max_left ..)
  have upper : Bound (P ⊗ₖ Q) m := by
    refine ⟨hm, fun x hx ↦ ?_⟩; obtain ⟨_, _, _, _, e⟩ := decomposition x hx
    have h := sector_rates P Q hP hQ ha hb 1 x hx
    simp only [pow_one, mul_one] at h
    apply h.trans; rw [e]
    let r := (parts x).1; let c := (parts x).2.1; let z := (parts x).2.2
    have pa := pow_le_pow_left₀ ha.1 (show a ≤ m from le_max_left ..) 2
    have pb := pow_le_pow_left₀ hb.1 (show b ≤ m from le_max_right ..) 2
    have pab := pow_le_pow_left₀ (mul_nonneg ha.1 hb.1)
      ((mul_le_of_le_one_right ha.1 hb1).trans (show a ≤ m from le_max_left ..)) 2
    have hr := mul_le_mul_of_nonneg_right pa (mul_nonneg (Nat.cast_nonneg (Fintype.card J)) (en r))
    have hc := mul_le_mul_of_nonneg_right pb (mul_nonneg (Nat.cast_nonneg (Fintype.card I)) (en c))
    have hz := mul_le_mul_of_nonneg_right pab (en z)
    change _ * energy r + _ * energy c + _ * energy z ≤
      m ^ 2 * (_ * energy r + _ * energy c + energy z)
    linarith only [hr, hc, hz]
  have hj := least ⟨m, upper⟩
  apply le_antisymm (hj.2 upper); apply max_le
  · apply hp.2; refine ⟨hj.1.1, fun r hr ↦ ?_⟩
    have hs : ∑ p : I × J, lift₁ r p = 0 := by simp [lift₁, Fintype.sum_prod_type, ← mul_sum, hr]
    have h := hj.1.2 (lift₁ r) hs; rw [(lifts P Q hP hQ r 0).1] at h
    simp only [energy, lift₁, Fintype.sum_prod_type, sum_const, card_univ,
      nsmul_eq_mul, ← mul_sum] at h
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < (Fintype.card J : ℝ))).mp
    unfold energy; linarith only [h]
  · apply hq.2; refine ⟨hj.1.1, fun c hc ↦ ?_⟩
    have hs : ∑ p : I × J, lift₂ c p = 0 := by simp [lift₂, Fintype.sum_prod_type, hc]
    have h := hj.1.2 (lift₂ c) hs; rw [(lifts P Q hP hQ 0 c).2] at h
    simp only [energy, lift₂, Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul] at h
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < (Fintype.card I : ℝ))).mp
    unfold energy; linarith only [h]

end MathlibExt.Combinatorics.TensorInteraction

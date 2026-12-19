/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic

/-!
# Meeting local time of two independent stationary walks

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.2.2, Definitions 4.31–4.32 and Lemma 4.33, pp. 106–109; §2.4.3, Lemma 2.55, p. 39. Vadhan
supplies the independent product-walk interpretation and spectral context. The two-time meeting
probabilities, finite moments and second-moment meeting bound are derived here; encounters across
time are not assumed independent.
-/

public section

namespace MathlibExt.Probability.MeetingLocalTimes

open Finset Matrix
open scoped Kronecker

variable {V : Type*} [Fintype V] [DecidableEq V] (P : Matrix V V ℝ)

private abbrev X (V : Type*) := V × V
private abbrev K := P ⊗ₖ P
private abbrev d (x : X V) : ℝ := if x.1 = x.2 then 1 else 0
private lemma ds (hp : P ∈ doublyStochastic ℝ V) : K P ∈ doublyStochastic ℝ (X V) := by
  rw [mem_doublyStochastic_iff_sum]; refine ⟨fun x y ↦ mul_nonneg (hp.1 _ _) (hp.1 _ _), ?_, ?_⟩
  · intro ⟨a, b⟩; simp [K, Fintype.sum_prod_type, ← mul_sum, sum_row_of_mem_doublyStochastic hp]
  · intro ⟨a, b⟩; simp [K, Fintype.sum_prod_type, ← mul_sum, sum_col_of_mem_doublyStochastic hp]

/-- **Uniform-start joint path mass.** On $N>0$ finite states with decidable equality, start
two walks independently and uniformly. The mass of their paired $n+1$ vertices is the product
of both walks' transition probabilities along their respective edges divided by $N^2$.
The real row kernel is doubly stochastic in the probability results below.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.2.2, Definitions 4.31–32 pp. 106–107 describe paired independent steps. Here the mass
includes two uniform starts and a finite ordered path. -/
@[expose] noncomputable def mass (n : ℕ) (w : Fin (n + 1) → V × V) : ℝ :=
  (∏ i : Fin n, P (w i.castSucc).1 (w i.succ).1 * P (w i.castSucc).2 (w i.succ).2) /
    (Fintype.card V : ℝ) ^ 2

/-- **Meeting local time in samples.** For a finite trajectory of two walks on a state space
with decidable equality, count one meeting for every sampled time with equal states. Count
the initial time and repeated meetings; $n$ transitions give $n+1$ opportunities to meet.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.2.2, Lemma 4.33 pp. 107–109 concerns the product walk; this count of its visits to the
diagonal is introduced here. -/
@[expose] def visits (n : ℕ) (w : Fin (n + 1) → V × V) : ℝ :=
  ∑ i, if (w i).1 = (w i).2 then 1 else 0

/-- **Stationary simultaneous-meeting lag.** For a real square matrix $P$ indexed by a finite
set of $N$ states with decidable equality, the sum of squares of the entries of $P^h$ divided
by $N^2$. For a doubly stochastic `P`, `joint` shows that this is the probability that the two
walks meet at two times `h` apart.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.2.2, Lemma 4.33 pp. 107–109 analyzes a product walk. The time-lag diagonal return statistic
for two uniform starts is derived here. -/
@[expose] noncomputable def lag (h : ℕ) := (∑ a, ∑ b, ((P ^ h) a b) ^ 2) / (Fintype.card V : ℝ) ^ 2

private lemma kp (n : ℕ) : K P ^ n = (P ^ n) ⊗ₖ (P ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => simp only [pow_succ, ih, mul_kronecker_mul, K]

omit [DecidableEq V] in
private lemma head (n : ℕ) (x : X V) (w : Fin (n + 1) → X V) :
    mass P (n + 1) (Fin.cons x w) = K P x (w 0) * mass P n w := by
  simp only [mass, Fin.prod_univ_succ, Fin.castSucc_zero, Fin.castSucc_succ,
    Fin.cons_zero, Fin.cons_succ]
  change (_ * _) / _ = (P x.1 (w 0).1 * P x.2 (w 0).2) * (_ / _); ring

private noncomputable abbrev E (n : ℕ) (F : (Fin (n + 1) → X V) → ℝ) := ∑ w, mass P n w * F w
omit [DecidableEq V] in
private lemma peel (n : ℕ) (F : (Fin (n + 2) → X V) → ℝ) : E P (n + 1) F =
    ∑ x : X V, ∑ w : Fin (n + 1) → X V, K P x (w 0) * mass P n w * F (Fin.cons x w) := by
  rw [E, ← (Fin.consEquiv (fun _ : Fin (n + 2) ↦ X V)).sum_comp, Fintype.sum_prod_type]
  apply sum_congr rfl; intro x _; apply sum_congr rfl; intro w _; rw [← head]; rfl

private lemma dropHead (hp : P ∈ doublyStochastic ℝ V) (n : ℕ) (F : (Fin (n + 1) → X V) → ℝ) :
    E P (n + 1) (fun w ↦ F (fun k ↦ w k.succ)) = E P n F := by
  rw [peel, sum_comm]
  simp only [Fin.cons_succ, ← sum_mul, sum_col_of_mem_doublyStochastic (ds P hp), one_mul, E]

-- A single inserted observable at the first sample may be pushed one step forward.
private lemma two (hp : P ∈ doublyStochastic ℝ V) (f g : X V → ℝ) (n : ℕ) (j : Fin (n + 1)) :
    E P n (fun w ↦ f (w 0) * g (w j)) = (f ⬝ᵥ (K P ^ (j : ℕ) *ᵥ g)) / (Fintype.card V : ℝ) ^ 2 := by
  induction n generalizing f g with
  | zero =>
    have e : j = 0 := by omega
    rw [e, E, ← (Equiv.funUnique (Fin 1) (X V)).symm.sum_comp]
    simp [mass, dotProduct, ← mul_sum]; ring
  | succ n ih =>
    cases j using Fin.cases with
    | zero =>
      rw [peel]; simp only [Fin.cons_zero]; rw [sum_comm]
      have shift w : (∑ x : X V, K P x (w 0) * mass P n w * (f x * g x)) =
          mass P n w * ((f * g) ᵥ* K P) (w 0) := by
        simp only [vecMul, dotProduct, Pi.mul_apply, mul_sum]; apply sum_congr rfl; intro x _; ring
      simp_rw [shift]; change E P n (fun w ↦ ((f * g) ᵥ* K P) (w 0)) = _
      have h := ih ((f * g) ᵥ* K P) (fun _ ↦ 1) (0 : Fin (n + 1))
      simp only [mul_one, Fin.val_zero, pow_zero, one_mulVec, dotProduct, ← mulVec_transpose,
        sum_mulVec_of_mem_doublyStochastic (transpose_mem_doublyStochastic_iff.mpr (ds P hp))] at h
      simpa only [Fin.val_zero, pow_zero, one_mulVec, ← mulVec_transpose, dotProduct,
        Pi.mul_apply] using h
    | succ k =>
      rw [peel, sum_comm]
      simp only [Fin.cons_succ, Fin.cons_zero]
      have eq w : (∑ x : X V, K P x (w 0) * mass P n w * (f x * g (w k))) =
          mass P n w * ((f ᵥ* K P) (w 0) * g (w k)) := by
        simp only [vecMul, dotProduct, mul_sum, sum_mul]; apply sum_congr rfl; intro x _; ring
      simp_rw [eq]; apply (ih _ _ k).trans
      rw [Fin.val_succ, pow_succ' (K P), ← mulVec_mulVec, dotProduct_mulVec f (K P)]

private lemma diagonal (h : ℕ) : d ⬝ᵥ ((K P) ^ h *ᵥ d) / (Fintype.card V : ℝ) ^ 2 = lag P h := by
  rw [kp]; simp [lag, d, dotProduct, mulVec, Fintype.sum_prod_type, ite_mul, mul_ite, sq]

/-- **Joint meeting probability at two sampled times.** For a finite nonempty state set with
decidable equality and a real doubly stochastic row kernel, consider independent uniform
starts and independent steps. At any two ordered times $i≤j$ among $n+1$ samples, the mass
of paths meeting at both times is the squared Frobenius norm of $P^{j-i}$ divided by $N^2$.
The two times may coincide, in which case the joint event is a single meeting.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.2.2, Lemma 4.33 pp. 107–109 uses tensor factorization; this joint-mass formula is calculated
here on the finite path law. -/
theorem joint (hp : P ∈ doublyStochastic ℝ V) (n : ℕ) (i j : Fin (n + 1)) (hij : i ≤ j) :
    (∑ w, mass P n w * ((if (w i).1 = (w i).2 then 1 else 0) *
      (if (w j).1 = (w j).2 then 1 else 0))) = lag P (j.val - i.val) := by
  change E P n (fun w ↦ d (w i) * d (w j)) = _
  induction n with
  | zero => have hi : i = 0 := by omega
            rw [hi, Fin.val_zero, Nat.sub_zero]; exact (two P hp d d _ _).trans (diagonal P _)
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simpa only [Fin.val_zero, Nat.sub_zero] using (two P hp d d _ j).trans (diagonal P _)
    | succ a => cases j using Fin.cases with
      | zero => change a.val + 1 ≤ 0 at hij; omega
      | succ b =>
        have e := dropHead P hp n (fun w ↦ d (w a) * d (w b))
        exact e.trans (by simpa using ih a b (Fin.succ_le_succ_iff.mp hij))

variable [Nonempty V]
private lemma zeroLag : lag P 0 = (Fintype.card V : ℝ)⁻¹ := by
  simp [lag, Matrix.one_apply, ite_pow]; field_simp

private lemma marginal (hp : P ∈ doublyStochastic ℝ V) (n : ℕ) (i : Fin (n + 1)) :
    E P n (fun w ↦ d (w i)) = (Fintype.card V : ℝ)⁻¹ := by
  have e := joint P hp n i i le_rfl
  simpa +contextual [E, d, ite_mul, zeroLag] using e

/-- **The joint path law is normalized.** For a finite nonempty vertex set with decidable
equality, a real doubly stochastic kernel, and any $n≥0$ synchronous steps, the ordered pair
trajectory weights are nonnegative and sum to one. Staying put and repeated meetings are allowed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.2.2, Definitions 4.31–32 pp. 106–107 describe independent paired walks. The uniform-start
path normalization is checked here. -/
theorem law (hp : P ∈ doublyStochastic ℝ V) (n : ℕ) :
    (∀ w, 0 ≤ mass P n w) ∧ ∑ w, mass P n w = 1 := by
  refine ⟨fun w ↦ div_nonneg (prod_nonneg fun _ _ ↦ mul_nonneg (hp.1 _ _) (hp.1 _ _))
    (sq_nonneg _), ?_⟩
  have h := two P hp (fun _ ↦ 1) (fun _ ↦ 1) n 0
  simpa [E, dotProduct, X, sq, Fintype.card_ne_zero] using h

omit [DecidableEq V] [Nonempty V] in
private lemma interchange {T : Type*} [Fintype T] (n : ℕ) (g : T → (Fin (n + 1) → X V) → ℝ) :
    E P n (fun w ↦ ∑ j, g j w) = ∑ j, E P n (g j) := by simp only [E, mul_sum]; rw [sum_comm]

/-- **Expected meeting local time.** For two independent uniform starts and a real doubly
stochastic kernel on $N>0$ finite states with decidable equality, the mean number of meetings
in the first $n+1$ samples is $(n+1)/N$. Times are not assumed independent of one another.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.2.2, Lemma 4.33 pp. 107–109 concerns independent walks; this expectation is obtained here by
summing their diagonal marginals. -/
theorem first (hp : P ∈ doublyStochastic ℝ V) (n : ℕ) :
    (∑ w, mass P n w * visits n w) = (n + 1 : ℝ) / Fintype.card V := by
  change E P n (fun w ↦ ∑ j, d (w j)) = _
  rw [interchange P n (fun j w ↦ d (w j))]; simp [marginal P hp, div_eq_mul_inv]

private lemma growth (hp : P ∈ doublyStochastic ℝ V) (n : ℕ) :
    E P (n + 1) (fun w ↦ (visits (n + 1) w) ^ 2) = (Fintype.card V : ℝ)⁻¹ +
    2 * (∑ j : Fin (n + 1), lag P (j.val + 1)) + E P n (fun w ↦ (visits n w) ^ 2) := by
  let b (w : Fin (n + 2) → X V) := visits n (fun k ↦ w k.succ)
  have expand w : (visits (n + 1) w) ^ 2 =
      d (w 0) + 2 * (∑ j : Fin (n + 1), d (w 0) * d (w j.succ)) + (b w) ^ 2 := by
    have e : visits (n + 1) w = d (w 0) + b w := Fin.sum_univ_succ _
    rw [e, ← mul_sum]; change _ = d (w 0) + 2 * (d (w 0) * b w) + (b w) ^ 2
    by_cases h : (w 0).1 = (w 0).2 <;> simp [d, h]; ring
  have term j : E P (n + 1) (fun w ↦ d (w 0) * d (w (Fin.succ j))) = lag P (j.val + 1) :=
    (two P hp d d _ j.succ).trans (diagonal P _)
  have e := interchange P (n + 1) (fun (j : Fin (n + 1)) w ↦ d (w 0) * d (w j.succ))
  simp_rw [term] at e
  have endPart := dropHead P hp n (fun w ↦ (visits n w) ^ 2)
  simp only [E, expand, mul_add, sum_add_distrib]; simp_rw [mul_left_comm (mass P _ _) 2, ← mul_sum]
  change E P (n + 1) (fun w ↦ d (w 0)) + 2 * _ + E P (n + 1) (fun w ↦ b w ^ 2) = _
  simp_rw [← mul_sum] at e
  change E P (n + 1) (fun w ↦ (b w) ^ 2) = _ at endPart
  rw [marginal P hp, ← e, endPart]

/-- **Exact second moment of the meeting count.** With two independent stationary walks on a
finite nonempty state space with decidable equality and real doubly stochastic row kernel,
write $t=n+1$ and $C_h=\|P^h\|_F^2/N^2$. The second moment is $t/N+2\sum_{h=1}^{t-1}(t-h)C_h$:
the diagonal counts a meeting once and the ordered unequal times contribute twice.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.2.2, Lemma 4.33 pp. 107–109 supplies the product-walk context. This second moment is proved
here without independence across time. -/
theorem second (hp : P ∈ doublyStochastic ℝ V) (n : ℕ) :
    (∑ w, mass P n w * (visits n w) ^ 2) = (n + 1 : ℝ) / Fintype.card V +
      2 * ∑ k ∈ range n, ((n : ℝ) - k) * lag P (k + 1) := by
  induction n with
  | zero =>
    have e : ∀ w : Fin 1 → X V, (visits 0 w) ^ 2 = d (w 0) := by
      intro w; have ev : visits 0 w = d (w 0) := Fin.sum_univ_one (fun i ↦ d (w i))
      rw [ev]; by_cases h : (w 0).1 = (w 0).2 <;> simp [d, h]
    simp only [e]; simpa [E] using marginal P hp 0 0
  | succ n ih =>
    change E P (n + 1) _ = _; rw [growth P hp]; change E P n _ = _ at ih
    rw [ih, Fin.sum_univ_eq_sum_range (fun k ↦ lag P (k + 1)), sum_range_succ]; push_cast
    have iden k : ((n : ℝ) + 1 - k) * lag P (k + 1) =
        ((n : ℝ) - k) * lag P (k + 1) + lag P (k + 1) := by ring
    simp_rw [iden, sum_add_distrib]; simp only [sum_range_succ]; ring

omit [Nonempty V] in
/-- **Spectral meeting-lag formula.** On a finite vertex set of $N$ states with decidable
equality, write $C_h$ for `lag P h`, the sum of the squared entries of $P^h$ divided by $N^2$.
If the real row kernel $P$ is symmetric, $N^2 C_h=\operatorname{tr}(P^{2h})$ and
$C_h=N^{-2}\sum_i λ_i^{2h}$ for the real eigenvalues of $P$, counted with
multiplicities. The algebraic identities do not need stochasticity. For a doubly stochastic
`P`, `joint` shows that $C_h$ is the probability that two independent walks with uniform
starts meet at two times $h$ apart.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.3, Lemma 2.55 pp. 39–40 uses orthogonal eigenmodes. -/
theorem spectral (hs : P.IsHermitian) (h : ℕ) :
    lag P h = (P ^ (2 * h)).trace / (Fintype.card V : ℝ) ^ 2 ∧
    lag P h = (∑ i, (hs.eigenvalues i) ^ (2 * h)) / (Fintype.card V : ℝ) ^ 2 := by
  have sym : (P ^ h).IsSymm := by
    ext i j
    simpa only [conjTranspose_apply, transpose_apply, star_trivial] using
      congrFun (congrFun (hs.pow h).eq i) j
  have e : lag P h = (P ^ (2 * h)).trace / (Fintype.card V : ℝ) ^ 2 := by
    rw [two_mul, pow_add]; unfold lag; apply congrArg (· / (Fintype.card V : ℝ) ^ 2)
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; rw [sym.apply i j, sq]
  refine ⟨e, e.trans (congrArg (· / (Fintype.card V : ℝ) ^ 2) ?_)⟩
  conv_lhs => rw [hs.spectral_theorem, ← map_pow, Unitary.conjStarAlgAut_apply, trace_mul_cycle]
  simp [diagonal_pow]

/-- **Spectral second moment of the local time.** For independent uniform starts on $N>0$
finite vertices with decidable equality and a symmetric real doubly stochastic kernel, the
second moment over $n+1$ samples is the one-time term plus the triangular lag sum of all even
powers of eigenvalues, including fixed and negative modes. No mixing assumption is needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.3, Lemma 2.55 p. 39 and §4.3.2.2, Lemma 4.33 p. 107, give spectral and tensor-product
context; the explicit meeting second moment is derived here. -/
theorem spectral_second (hp : P ∈ doublyStochastic ℝ V) (hs : P.IsHermitian) (n : ℕ) :
    (∑ w, mass P n w * (visits n w) ^ 2) = (n + 1 : ℝ) / Fintype.card V +
      2 * ∑ k ∈ range n, ((n : ℝ) - k) *
        ((∑ i, (hs.eigenvalues i) ^ (2 * (k + 1))) / (Fintype.card V : ℝ) ^ 2) := by
  rw [second P hp]; simp_rw [(spectral P hs _).2]

/-- **Second-moment lower bound for at least one meeting.** For two independent uniform-start
walks on a finite nonempty state space with decidable equality and real doubly stochastic row
kernel, the probability of a simultaneous visit by time $n$, including time zero, is at least
the square of $(n+1)/N$ divided by the explicit second moment. There is at least one sample;
no irreducibility, positive gap or symmetry is assumed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.2.2, Lemma 4.33 pp. 107–109 supplies product-walk context. This hitting-probability
inequality follows here by weighted Cauchy–Schwarz. -/
theorem at_least_one (hp : P ∈ doublyStochastic ℝ V) (n : ℕ) :
    ((n + 1 : ℝ) / Fintype.card V) ^ 2 / ((n + 1 : ℝ) / Fintype.card V +
      2 * ∑ k ∈ range n, ((n : ℝ) - k) * lag P (k + 1)) ≤
      ∑ w, if 0 < visits n w then mass P n w else 0 := by
  let m := mass P n; let L := visits (V := V) n
  let a w := if 0 < L w then Real.sqrt (m w) else 0
  let b w := Real.sqrt (m w) * L w
  have sqr w : (Real.sqrt (m w)) ^ 2 = m w := Real.sq_sqrt ((law P hp n).1 w)
  have aa w : (a w) ^ 2 = if 0 < L w then m w else 0 := by dsimp [a]; split_ifs <;> simp [sqr]
  have bb w : (b w) ^ 2 = m w * (L w) ^ 2 := by simp only [b, mul_pow, sqr]
  have ab w : a w * b w = m w * L w := by
    by_cases h : 0 < L w
    · simp only [a, b, ite_eq_left h, ← mul_assoc, ← sq, sqr]
    · have z : L w = 0 := le_antisymm (le_of_not_gt h)
        (sum_nonneg fun i _ ↦ by split_ifs <;> norm_num)
      simp [a, b, z]
  have cs := sum_mul_sq_le_sq_mul_sq univ a b
  simp only [aa, bb, ab] at cs
  change (∑ w, mass P n w * visits n w) ^ 2 ≤ _ * (∑ w, mass P n w * (visits n w) ^ 2) at cs
  rw [first P hp, second P hp] at cs
  have pos : 0 < (n + 1 : ℝ) / Fintype.card V := by positivity
  apply (div_le_iff₀ ?_).mpr cs
  by_contra! neg
  have prob : 0 ≤ ∑ w, if 0 < L w then m w else 0 := sum_nonneg fun w _ ↦ by split_ifs <;>
    first | exact (law P hp n).1 w | exact le_rfl
  exact (not_le_of_gt (sq_pos_of_pos pos)) (cs.trans (mul_nonpos_of_nonneg_of_nonpos prob neg))

end MathlibExt.Probability.MeetingLocalTimes

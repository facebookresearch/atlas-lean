/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.RotationMapExpansion
public import MathlibExt.Probability.MarkovMixing
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Entropy-deficit extraction by a labeled expander walk

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.2, Proposition 6.21 and Theorem 6.22, pp. 183–184; The book obtains explicit extractors
from powered expanders; here discrepancy and finite-step extraction are proved for a supplied
labeled graph. -/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

@[expose] public section

namespace MathlibExt.InformationTheory.WalkEntropyExtraction

open MathlibExt.Combinatorics MathlibExt.Probability.MarkovMixing Finset Real
open scoped BigOperators

variable {V L : Type*}

/-- **Seeded walk endpoint.** Given a regular multigraph specified by an involutive rotation
map, start at $x$ and follow the $t$ labels in order. At zero steps the output is $x$ itself.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.2, Theorem 6.22, pp. 183–184; The source takes a power of an expander; here a rotation map
and an ordered tuple of labels define the endpoint, including the empty walk. -/
def endpoint (G : RotationMap V L) : (t : ℕ) → V → (Fin t → L) → V
  | 0, x, _ => x
  | t+1, x, s => endpoint G t (G.rot (x,s 0)).1 (Fin.tail s)

/-- **Output mass with independent labels.** For finite vertices and nonempty finite labels,
weight the starting vertex by the input probability $p(x)$, and average endpoint indicators
over the whole uniform $t$-tuple seed space. This is the law of the deterministic seeded map.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.2, Theorem 6.22, pp. 183–184; The source samples expander steps; here the endpoint law sums
over independent uniform label tuples and a given start distribution. -/
noncomputable def output [Fintype V] [Fintype L] [DecidableEq V] (G : RotationMap V L)
    (t : ℕ) (p : V → ℝ) (y : V) := ∑ x, p x * 𝔼 s, (if endpoint G t x s = y then (1:ℝ) else 0)

private lemma test_walk [Fintype L] (G : RotationMap V L) (g : V → ℝ) (t : ℕ)
    (x : V) : (𝔼 s, g (endpoint G t x s)) = (G.normalizedWalk^[t]) g x := by
  induction t generalizing x with
  | zero => simp [endpoint]
  | succ t ih =>
    let e := Fin.consEquiv (fun _ : Fin (t+1) ↦ L)
    rw [← Fintype.expect_equiv e (fun s ↦ g (endpoint G (t+1) x (e s)))
      (fun s ↦ g (endpoint G (t+1) x s)) (fun _ ↦ rfl),
      ← univ_product_univ, expect_product, Function.iterate_succ_apply']
    simp only [e, Fin.consEquiv_apply, endpoint, Fin.cons_zero, Fin.tail_cons, ih,
      Fintype.expect_eq_sum_div_card, RotationMap.normalizedWalk, div_eq_inv_mul]

private lemma adjoint [Fintype V] [Nonempty V] [Fintype L] (G : RotationMap V L) (p g : V → ℝ)
    (t : ℕ) : (∑ x, p x * (G.normalizedWalk^[t] g) x) = ∑ x, (G.normalizedWalk^[t] p) x * g x := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    have H := G.normalizedWalk_selfAdjoint p ((G.normalizedWalk^[t]) g)
    simp only [Fintype.expect_eq_sum_div_card] at H
    have H' := (div_left_inj₀ (by positivity : (Fintype.card V : ℝ) ≠ 0)).mp H
    rw [Function.iterate_succ_apply' _ _ g, ← H', ih, Function.iterate_succ_apply]

/-- **Walk law equals powered normalized adjacency.** On a nonempty finite rotation-map graph
with finite labels, applying the normalized walk $t$ times gives the same masses as averaging
over all label tuples. The identity allows signed input and uses zero for an empty average.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.2, Theorem 6.22 and remark, pp. 183–184; The source suggests an ℓ₂ walk analysis; here
equality of the label-tuple law and the powered walk is proved even for signed input weights. -/
theorem output_eq [Fintype V] [Nonempty V] [Fintype L] [DecidableEq V]
    (G : RotationMap V L) (t : ℕ) (p : V → ℝ) : output G t p = (G.normalizedWalk^[t]) p := by
  funext y
  let g (z : V) := if z = y then (1:ℝ) else 0
  change ∑ x, p x * (𝔼 s, g (endpoint G t x s)) = _
  simp_rw [test_walk, adjoint]; simp [g, mul_ite]

/-- **Collision deficit under an atom cap.**
For a probability law $p$ on $N>0$ vertices with $0\le p(x)\le1/K$ for a positive integer $K$,
the squared Euclidean distance to the uniform law is at most $1/K-1/N$. The positivity of $K$ is
kept for the reading $p(x)\le1/K$; the proof does not use it.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.2, Theorem 6.22 and remark, pp. 183–184; For the suggested ℓ₂ proof, the estimate 1/K−1/N
on squared distance from uniform is derived here from the atom cap. -/
theorem collision [Fintype V] [Nonempty V] {K : ℕ} (_hK : 0 < K) (p : V → ℝ)
    (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1 / (K : ℝ)) (hs : ∑ x, p x = 1) :
    ∑ x, (p x - 1/(Fintype.card V : ℝ))^2 ≤ 1 / (K : ℝ) - 1/(Fintype.card V : ℝ) := by
  let N : ℝ := Fintype.card V
  have hN : N ≠ 0 := by dsimp [N]; positivity
  have H : ∑ x, (p x)^2 ≤ 1 / (K : ℝ) := by
    calc
      _ ≤ ∑ x, p x * (1 / (K : ℝ)) := sum_le_sum fun x _ ↦ by
        rw [sq]; exact mul_le_mul_of_nonneg_left (hp x).2 (hp x).1
      _ = _ := by rw [← sum_mul, hs, one_mul]
  have he x : (p x - 1/N)^2 = (p x)^2 - (2/N)*p x + (1/N)^2 := by ring
  change ∑ x, (p x - 1/N)^2 ≤ _
  simp only [he, sum_add_distrib, sum_sub_distrib, ← mul_sum, hs, mul_one, sum_const, card_univ,
    nsmul_eq_mul]
  change _ - 2/N + N*(1/N)^2 ≤ 1 / (K : ℝ) - 1/N
  rw [show N*(1/N)^2 = 1/N by field_simp, show 2/N = 1/N + 1/N by ring]; linarith

private lemma iter_sum [Fintype V] [Nonempty V] [Fintype L] [Nonempty L] (G : RotationMap V L)
    (f : V → ℝ) (t : ℕ) : ∑ x, (G.normalizedWalk^[t] f) x = ∑ x, f x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have H := G.expect_normalizedWalk ((G.normalizedWalk^[t]) f)
    simp only [Fintype.expect_eq_sum_div_card] at H
    rw [Function.iterate_succ_apply']; exact ((div_left_inj₀ (by positivity)).mp H).trans ih

private lemma step_sub [Fintype L] (G : RotationMap V L) (f g : V → ℝ) :
    G.normalizedWalk (f-g) = G.normalizedWalk f - G.normalizedWalk g := by
  ext x; simp [RotationMap.normalizedWalk, sum_sub_distrib, mul_sub]

/-- **Squared contraction after independent labeled steps.** For a finite positive-degree
rotation-map graph with normalized spectral parameter $\lambda$, a source law of total mass one,
and any $t\ge0$, the squared distance to uniform contracts by a factor at most $\lambda^{2t}$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.2, Theorem 6.22 and remark, pp. 183–184; The source notes one-step ℓ₂ contraction; here the
squared centered norm after t labeled steps is bounded by λ^(2t) times its initial value. -/
theorem contract [Fintype V] [Nonempty V] [Fintype L] [Nonempty L] [DecidableEq V]
    (G : RotationMap V L) {lam : ℝ} (hG : G.IsNDLambdaGraph lam) (p : V → ℝ)
    (hs : ∑ x, p x = 1) (t : ℕ) : let u := 1/(Fintype.card V : ℝ)
    ∑ x, (output G t p x - u)^2 ≤ (lam ^ t)^2 * ∑ x, (p x - u)^2 := by
  intro u; rw [output_eq]
  have hb := (G.isWalkBound_iff_isNDLambdaGraph lam).mpr hG
  have hN : (Fintype.card V : ℝ) ≠ 0 := by positivity
  induction t with
  | zero => simp
  | succ t ih =>
    let f := (G.normalizedWalk^[t]) p
    let c := f - fun _ ↦ u
    have hzero : ∑ x, c x = 0 := by simp [c, f, sum_sub_distrib, iter_sum, hs, u, hN]
    have H := hb.2 c (by simp [Fintype.expect_eq_sum_div_card, hzero])
    simp only [Fintype.expect_eq_sum_div_card, ← mul_div_assoc] at H
    have H' := (div_le_div_iff_of_pos_right (show 0 < (Fintype.card V : ℝ) by positivity)).mp H
    have hw : G.normalizedWalk c = G.normalizedWalk f - (fun _ ↦ u) := by
      rw [show c = _ from rfl, step_sub, G.normalizedWalk_const]
    rw [Function.iterate_succ_apply']; rw [hw] at H'
    calc
      _ ≤ lam ^ 2 * ∑ x, (f x - u)^2 := H'
      _ ≤ lam ^ 2 * ((lam^t)^2 * ∑ x, (p x - u)^2) := mul_le_mul_of_nonneg_left ih (sq_nonneg _)
      _ = _ := by rw [pow_succ]; ring

/-- **Extraction from a source with bounded atom masses.** Let a labeled regular multigraph
on $N>0$ vertices have positive degree and normalized spectral bound $\lambda$. Starting
from any probability law whose atom masses are at most $1/K$ for an integer $1\le K\le N$,
the endpoint after $t$ independent uniform labels is a probability law within total variation
$\tfrac12\lambda^t\sqrt{N/K-1}$ of uniform. This covers zero steps and the uniform input cap.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.2, Theorem 6.22, pp. 183–184; The book gives an explicit n-bit extractor; here a supplied
spectral graph yields the TV bound λᵗ√(N/K−1)/2 for its endpoint. -/
theorem extract [Fintype V] [Nonempty V] [Fintype L] [Nonempty L] [DecidableEq V]
    (G : RotationMap V L) {lam : ℝ} (hG : G.IsNDLambdaGraph lam) {K : ℕ}
    (hK : 0 < K) (hKN : K ≤ Fintype.card V) (p : V → ℝ)
    (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1 / (K : ℝ)) (hs : ∑ x, p x = 1) (t : ℕ) :
    let N := (Fintype.card V : ℝ)
    let P := output G t p
    ((∀ x, 0 ≤ P x) ∧ ∑ x, P x = 1) ∧
      tvDist P (fun _ ↦ 1/N) ≤ lam^t * sqrt (N/K - 1) / 2 := by
  intro N P
  have hN : 0 < N := by dsimp [N]; positivity
  have hk : (0 : ℝ) < K := by exact_mod_cast hK
  have hr : 0 ≤ N/K - 1 := sub_nonneg.mpr ((one_le_div₀ hk).mpr (by dsimp [N]; exact_mod_cast hKN))
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x; unfold P output; apply sum_nonneg
    intro v _; apply mul_nonneg (hp v).1
    rw [Fintype.expect_eq_sum_div_card]; apply div_nonneg _ (Nat.cast_nonneg _)
    exact sum_nonneg fun _ _ ↦ by split <;> norm_num
  · change ∑ x, output G t p x = 1; rw [output_eq, iter_sum, hs]
  · let f x := P x - 1/N
    have H : (∑ x, |f x|)^2 ≤ N * ∑ x, (f x)^2 := by
      simpa [sq_abs] using (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun x ↦ |f x|))
    have he : ∑ x, (f x)^2 ≤ (lam^t)^2 * (1/(K:ℝ)-1/N) :=
      (contract G hG p hs t).trans (mul_le_mul_of_nonneg_left (collision hK p hp hs) (sq_nonneg _))
    have hid : N*(1/(K:ℝ)-1/N) = N/K-1 := by field_simp
    rw [tvDist_eq_sum_abs_sub_div_two]; apply div_le_div_of_nonneg_right _ (by norm_num)
    change ∑ x, |f x| ≤ _
    apply (sq_le_sq₀ (sum_nonneg fun _ _ ↦ abs_nonneg _)
      (mul_nonneg (pow_nonneg hG.1 _) (sqrt_nonneg _))).mp
    rw [mul_pow, sq_sqrt hr]
    calc
      _ ≤ N * ((lam^t)^2 * (1/(K:ℝ)-1/N)) := H.trans (mul_le_mul_of_nonneg_left he hN.le)
      _ = _ := by rw [mul_left_comm, hid]

/-- **Sufficient steps at fixed gap.** On the preceding positive-degree labeled regular graph,
assume the normalized spectral parameter satisfies $0\le\lambda<1$, with a normalized source
capped at $1/K$ for $1\le K\le N$. For every $\varepsilon>0$, error at most $\varepsilon$
follows once $t\ge\lceil(\ln(N/K)/2-\ln\varepsilon)/(1-\lambda)\rceil$. When $N=2^n$ and
$K=2^k$, the numerator is $(n-k)\ln(2)/2+\ln(1/\varepsilon)$. No explicit expander is asserted.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.2, Theorem 6.22, pp. 183–184; The source gives O(n−k+log(1/ε)) seed bits; here a sufficient
rounded step count in natural logs and the given gap 1−λ is proved. -/
theorem sufficient_steps [Fintype V] [Nonempty V] [Fintype L] [Nonempty L] [DecidableEq V]
    (G : RotationMap V L) {lam : ℝ} (hG : G.IsNDLambdaGraph lam) (hl : lam < 1) {K : ℕ}
    (hK : 0 < K) (hKN : K ≤ Fintype.card V) (p : V → ℝ)
    (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1 / (K : ℝ)) (hs : ∑ x, p x = 1) {ε : ℝ} (hε : 0 < ε)
    (t : ℕ) (ht : ⌈(log (Fintype.card V / (K : ℝ)) / 2 - log ε) / (1 - lam)⌉₊ ≤ t) :
    tvDist (output G t p) (fun _ ↦ 1/(Fintype.card V : ℝ)) ≤ ε := by
  let R := Fintype.card V / (K : ℝ)
  have hr : 0 < R := by dsimp [R]; positivity
  have htime : (log R / 2 - log ε)/(1-lam) ≤ (t : ℝ) := Nat.ceil_le.mp ht
  have ht' := (div_le_iff₀ (sub_pos.mpr hl)).mp htime
  have hl' : lam ≤ exp (lam-1) := by linarith [add_one_le_exp (lam-1)]
  have hpow : lam^t ≤ exp (t*(lam-1)) := by
    rw [exp_nat_mul]; exact pow_le_pow_left₀ hG.1 hl' t
  have hroot : sqrt (R-1) ≤ exp (log R / 2) := by
    rw [← log_sqrt hr.le, exp_log (sqrt_pos_of_pos hr)]; exact sqrt_le_sqrt (by linarith)
  apply (extract G hG hK hKN p hp hs t).2.trans
  change lam^t * sqrt (R-1) / 2 ≤ ε
  have H := mul_le_mul hpow hroot (sqrt_nonneg _) (exp_pos _).le
  rw [← exp_add] at H
  have he : exp (t*(lam-1) + log R / 2) ≤ ε := by
    rw [← exp_log hε]; exact exp_le_exp.mpr (by linarith)
  linarith

/-- **Bit seed for a power-of-two degree.** If the finite label set has size $2^r$, sampling
$t$ independent uniform labels is equivalent to sampling a uniform $rt$-bit string by a
bijection. This is a randomness count, not a bound on evaluating the rotation map.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.2, Theorem 6.22, p. 183; The source counts labels of a graph power in bits; here a degree
of 2ʳ yields an exact bijection with rt seed bits, not an evaluation bound. -/
noncomputable def bitSeed (L : Type*) [Fintype L] (r t : ℕ) (h : Fintype.card L = 2 ^ r) :
    (Fin (r*t) → Bool) ≃ (Fin t → L) := Fintype.equivOfCardEq (by simp [h, pow_mul])

private lemma tv_tests [Fintype V] (a b : V → ℝ) (hs : ∑ x, a x = ∑ x, b x) (ε : ℝ) :
    tvDist a b ≤ ε ↔ ∀ T : Finset V, |∑ x ∈ T, (a x-b x)| ≤ ε := by
  classical
  let d x := a x-b x
  let B := univ.filter (fun x ↦ 0 ≤ d x)
  have hzero : ∑ x, d x = 0 := by simp [d, sum_sub_distrib, hs]
  have hsplit : ∀ x, |d x| = 2*(if 0 ≤ d x then d x else 0)-d x := by
    intro x; split <;> rename_i hx
    · rw [abs_of_nonneg hx]; ring
    · rw [abs_of_neg (lt_of_not_ge hx)]; ring
  have he : tvDist a b = ∑ x ∈ B, d x := by
    rw [tvDist_eq_sum_abs_sub_div_two]
    change (∑ x, |d x|)/2 = _
    simp_rw [hsplit, sum_sub_distrib, ← mul_sum, ← sum_filter, hzero]; ring
  rw [he]
  constructor
  · intro h T
    have H (A : Finset V) : ∑ x ∈ A, d x ≤ ∑ x ∈ B, d x := by
      calc
        _ ≤ ∑ x ∈ A, max (d x) 0 := sum_le_sum fun x _ ↦ le_max_left ..
        _ ≤ ∑ x, max (d x) 0 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ le_max_right ..)
        _ = _ := by simp [B, max_def', sum_filter]
    have hc := sum_add_sum_compl T d; rw [hzero] at hc
    exact abs_le.mpr ⟨by linarith [(H Tᶜ).trans h], (H T).trans h⟩
  · intro h; exact (le_abs_self _).trans (h B)

/-- **Discrepancy test for a flat source.** For a nonempty left set $S$ and positive finite
degree $D$, sample a uniform labeled edge from $S$. Its output is within TV $\varepsilon$ of
uniform on the $N>0$ right vertices exactly when every right subset $T$ has edge fraction
$e(S,T)/(|S|D)$ within $\varepsilon$ of $|T|/N$. Requiring this for all sets of one size gives
the flat-source form. Parallel edges are counted with multiplicity.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.2, Proposition 6.21, p. 183; The source characterizes extraction by edge discrepancy for
all K-sets; here the equivalence is for the output law of a given flat support. -/
theorem discrepancy {X : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype L] [Nonempty L]
    (f : X → L → V) (S : Finset X) (hS : S.Nonempty) (ε : ℝ) :
    let A := fun (e : S × L) ↦ f e.1 e.2
    let M := (S.card : ℝ) * Fintype.card L
    let N := (Fintype.card V : ℝ)
    tvDist (fun y ↦ (#{e | A e = y} : ℝ)/M) (fun _ ↦ 1/N) ≤ ε ↔
      ∀ T : Finset V, |(#{e | A e ∈ T} : ℝ)/M - T.card/N| ≤ ε := by
  intro A M N
  have hM : M ≠ 0 := by have := hS.card_pos; dsimp [M]; positivity
  have hN : N ≠ 0 := by dsimp [N]; positivity
  have he (T : Finset V) : (∑ y ∈ T, (#{e | A e = y} : ℝ)/M) = (#{e | A e ∈ T} : ℝ)/M := by
    rw [← sum_div, ← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
  rw [tv_tests]
  · simp only [sum_sub_distrib, he, sum_const, nsmul_eq_mul, mul_one_div]
  · rw [he]; simp [N, M, div_self hM]

end MathlibExt.InformationTheory.WalkEntropyExtraction

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.StickyKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Products of exponentials of equal-input Markov generators

For a nonnegative vector of rates, an equal-input generator has its off-diagonal entry in
column $j$ equal to the $j$-th rate. Successive transitions with different rate vectors need
not commute, yet the ordered product is again the exponential of an equal-input generator.
-/

open Finset Matrix NormedSpace

namespace ProbabilityTheory.EqualInputProduct

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private abbrev M (ι : Type*) := Matrix ι ι ℝ

private noncomputable def φ (c : ℝ) := if c = 0 then 1 else (1 - Real.exp (-c)) / c

private noncomputable def G (a : ι → ℝ) : M ι := equalInput a - (∑ i, a i) • 1

private lemma cancel (u : ℝ) : φ u * u = 1 - Real.exp (-u) := by
  by_cases hu : u = 0 <;> simp [φ, hu]

private lemma pos {u : ℝ} (hu : 0 ≤ u) : 0 < φ u := by
  rcases eq_or_lt_of_le hu with h | h
  · simp [φ, ← h]
  · rw [φ, ite_eq_right h.ne']
    exact div_pos (sub_pos.mpr (by simpa using Real.exp_lt_exp.mpr (neg_lt_zero.mpr h))) h

private lemma rate (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) : IsRateMatrix (G a) where
  nonneg_of_ne i j h := by simpa [G, h] using ha j
  sum_row i := by simp [G, Matrix.sub_apply, Matrix.one_apply, Finset.sum_sub_distrib, mul_ite]

private lemma expG (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) : exp (G a) = 1 + φ (∑ i, a i) • G a := by
  let c := ∑ i, a i
  by_cases hc : c = 0
  · have hz : ∀ i, a i = 0 := fun i ↦
      (sum_eq_zero_iff_of_nonneg (fun j _ ↦ ha j)).mp hc i (mem_univ i)
    have hG : G a = 0 := by ext i j; simp [G, hz]
    simp [hG]
  · let p := fun i ↦ a i / c
    have hp : ∑ i, p i = 1 := by simp [p, ← Finset.sum_div, c, hc]
    have he : G a = equalInputRate p c := by
      ext i j
      simp only [G, equalInputRate, Matrix.sub_apply, Matrix.smul_apply, equalInput_apply,
        smul_eq_mul, p]
      change a j - c * _ = c * (a j / c - _); field_simp
    have h := ctmcTransition_equalInputRate hp c 1
    simp only [ctmcTransition, one_smul, mul_one, ← he] at h
    rw [h]; ext i j
    simp only [stickyKernel, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      equalInput_apply, G, p, smul_eq_mul]
    change _ = (1 : M ι) i j + φ c * (a j - c * (1 : M ι) i j)
    simp only [φ, ite_eq_right hc]; field_simp; ring

private lemma cross (a b : ι → ℝ) : G a * G b = (-(∑ i, b i)) • G a := by
  have h : equalInput a * equalInput b = (∑ i, a i) • equalInput b := by
    ext i j; simp [Matrix.mul_apply, ← Finset.sum_mul]
  simp only [G, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, h, one_mul, mul_one]
  ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

private lemma coeffs {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Real.exp (-d) * φ c / φ (c + d) * c + φ d / φ (c + d) * d = c + d := by
  have e := cancel (c + d)
  rw [neg_add, Real.exp_add] at e
  have hn := (pos (add_nonneg hc hd)).ne'
  field_simp; linear_combination Real.exp (-d) * cancel c + cancel d - e

private lemma product (a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    let c := ∑ i, a i
    let d := ∑ i, b i
    let s := Real.exp (-d) * φ c / φ (c + d)
    let t := φ d / φ (c + d)
    let w := fun j ↦ s * a j + t * b j
    let R := s • G a + t • G b
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = c + d ∧ R = equalInput w - (c + d) • 1 ∧ IsRateMatrix R ∧
      exp (G a) * exp (G b) = exp R := by
  intro c d s t w R
  have hc : 0 ≤ c := sum_nonneg fun i _ ↦ ha i
  have hd : 0 ≤ d := sum_nonneg fun i _ ↦ hb i
  have hp := pos (add_nonneg hc hd)
  have hs : 0 ≤ s := (div_pos (mul_pos (Real.exp_pos _) (pos hc)) hp).le
  have ht : 0 ≤ t := (div_pos (pos hd) hp).le
  have hw (i) : 0 ≤ w i := add_nonneg (mul_nonneg hs (ha i)) (mul_nonneg ht (hb i))
  have hst : s * c + t * d = c + d := coeffs hc hd
  have hsum : ∑ i, w i = c + d := by simp only [w, sum_add_distrib, ← Finset.mul_sum]; exact hst
  have he : R = equalInput w - (c + d) • 1 := by
    ext i j
    simp only [R, G, w, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      equalInput_apply, smul_eq_mul]
    change s * (a j - c * _) + t * (b j - d * _) = s * a j + t * b j - (c + d) * _
    rw [← hst]; ring
  have hR : R = G w := by rw [G, hsum, he]
  refine ⟨hw, hsum, he, hR ▸ rate w hw, ?_⟩
  rw [expG a ha, expG b hb, hR, expG w hw, hsum, ← hR]
  change (1 + φ c • G a) * (1 + φ d • G b) = 1 + φ (c + d) • R
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_smul_comm, cross, R,
    smul_add, smul_smul]
  -- The cross term dampens the first generator by the persistence of the second.
  have h₁ : φ (c + d) * s = Real.exp (-d) * φ c := by dsimp only [s]; field_simp
  have h₂ : φ (c + d) * t = φ d := by dsimp only [t]; field_simp
  rw [h₁, h₂]; ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [show (∑ i, b i) = d from rfl]
  have he' : Real.exp (-d) = 1 - φ d * d := by linarith [cancel d]
  rw [he']; ring

/-- **An ordered product of equal-input transitions has an explicit equal-input generator.**

Let $Q=\mathbf 1 a^\top-cI$ and $Q'=\mathbf 1 b^\top-dI$ have nonnegative input rates with
sums $c$ and $d$. Write $\phi(t)=(1-e^{-t})/t$ for $t>0$ and $\phi(0)=1$. Then

$$e^Q e^{Q'}=e^R,\qquad R=sQ+tQ',\quad
s=\frac{e^{-d}\phi(c)}{\phi(c+d)},\quad t=\frac{\phi(d)}{\phi(c+d)}.$$

The rates $w_j=s a_j+t b_j$ are nonnegative and sum to $c+d$.
Thus $R=\mathbf 1 w^\top-(c+d)I$ has nonnegative off-diagonal entries and zero row sums.
No commutativity or common equilibrium law is assumed.

Source: M. Baake and J. Sumner, *Notes on Markov embedding*, Linear Algebra and its
Applications 594 (2020), 262–299, [DOI](https://doi.org/10.1016/j.laa.2020.02.016), read in
[arXiv:1903.08736v2](https://arxiv.org/pdf/1903.08736v2#page=16), (14)–(15), p. 16. The
zero-parameter cases of (15) and the cases of at most one state are proved here. -/
public theorem exp_mul_exp_generator (a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    let c := ∑ i, a i
    let d := ∑ i, b i
    let Q := equalInput a - c • (1 : Matrix ι ι ℝ)
    let Q' := equalInput b - d • (1 : Matrix ι ι ℝ)
    let f := fun u : ℝ ↦ if u = 0 then 1 else (1 - Real.exp (-u)) / u
    let s := Real.exp (-d) * f c / f (c + d)
    let t := f d / f (c + d)
    let w := fun j ↦ s * a j + t * b j
    let R := s • Q + t • Q'
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = c + d ∧ R = equalInput w - (c + d) • 1 ∧
      IsRateMatrix R ∧ NormedSpace.exp Q * NormedSpace.exp Q' = NormedSpace.exp R := by
  exact product a b ha hb

end ProbabilityTheory.EqualInputProduct

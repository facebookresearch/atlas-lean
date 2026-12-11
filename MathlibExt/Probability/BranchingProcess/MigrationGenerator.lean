/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.MultitypeFellerDiffusion
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.RateMatrix
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Branching and migration on finite mass grids -/

public section

open Finset Matrix Filter Set Real ProbabilityTheory
open scoped Topology

namespace MathlibExt.Probability.MultitypeFellerDiffusion

variable {d : ℕ}

private lemma scaled_increment {g : ℝ → ℝ} {c : ℝ} (hg : HasDerivAt g c 0) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) * (g (1 / N) - g 0)) atTop (𝓝 c) := by
  simpa [Function.comp_def, smul_eq_mul] using hg.tendsto_slope_zero_right.comp
    (tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))

private lemma exp_step (a : ℝ) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) * (exp (a / N) - 1)) atTop (𝓝 a) := by
  simpa [div_eq_mul_inv] using scaled_increment (((hasDerivAt_id' (0 : ℝ)).const_mul a).exp)

private lemma cosh_step (a : ℝ) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) ^ 2 * (cosh (a / N) - 1)) atTop (𝓝 (a ^ 2 / 2)) := by
  -- The half-angle identity reduces the quadratic cosh limit to a first derivative.
  have ht : Tendsto (fun N : ℕ ↦ (N : ℝ) * sinh (a / 2 / N)) atTop (𝓝 (a / 2)) := by
    simpa [div_eq_mul_inv] using
      scaled_increment (((hasDerivAt_id' (0 : ℝ)).const_mul (a / 2)).sinh)
  convert (ht.pow 2).const_mul 2 using 1
  · funext N
    rw [show a / (N : ℝ) = 2 * (a / 2 / N) by ring, cosh_two_mul, cosh_sq]; ring
  · congr 1; ring

private noncomputable abbrev coeff (A : Matrix (Fin d) (Fin d) ℝ) (γ : ℝ) (f : Fin d → ℝ)
    (N : ℕ) (i : Fin d) := (N : ℝ) * ∑ j ∈ univ.erase i, A i j * (exp ((f i - f j) / N) - 1)
      + γ * (N : ℝ) ^ 2 * (cosh (f i / N) - 1)

private lemma coeff_limit {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsRateMatrix A) (γ : ℝ)
    (f : Fin d → ℝ) (i : Fin d) :
    Tendsto (fun N ↦ coeff A γ f N i) atTop (𝓝 (branchingMechanism (γ / 2) 0 A f i)) := by
  have hm := tendsto_finsetSum (univ.erase i) fun j _ ↦ (exp_step (f i - f j)).const_mul (A i j)
  convert hm.add ((cosh_step (f i)).const_mul γ) using 1
  · funext N; simp only [coeff, mul_sum]; congr 1
    · apply sum_congr rfl; intros; ring
    · ring
  · rw [sum_erase_eq_sub (mem_univ i), branchingMechanism, Matrix.mulVec, dotProduct]
    simp only [sub_self, mul_zero, sub_zero, mul_sub, sum_sub_distrib, ← sum_mul, hA.sum_row,
      zero_mul]; congr 1; ring

private noncomputable abbrev jumps (A : Matrix (Fin d) (Fin d) ℝ) (γ : ℝ) (N : ℕ)
    (F : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :=
  ∑ i, (N : ℝ) * x i * ((∑ j ∈ univ.erase i, A i j *
    (F (x - Pi.single i (1 / (N : ℝ)) + Pi.single j (1 / (N : ℝ))) - F x)) +
    (N : ℝ) * γ / 2 * (F (x + Pi.single i (1 / (N : ℝ))) - F x +
      (F (x - Pi.single i (1 / (N : ℝ))) - F x)))

private lemma factor (A : Matrix (Fin d) (Fin d) ℝ) (γ : ℝ) (N : ℕ) (f x : Fin d → ℝ) :
    jumps A γ N (laplaceTest f) x = ∑ i, (laplaceTest f x * x i) * coeff A γ f N i := by
  let step (i : Fin d) : Fin d → ℝ := Pi.single i (1 / (N : ℝ))
  have hd (i : Fin d) : f ⬝ᵥ step i = f i / N := by
    simp only [step, dotProduct_single, mul_one_div]
  have pp (i : Fin d) : laplaceTest f (x + step i) = laplaceTest f x * exp (-(f i / N)) := by
    simp only [laplaceTest, dotProduct_add, hd, neg_add, exp_add]
  have mm (i : Fin d) : laplaceTest f (x - step i) = laplaceTest f x * exp (f i / N) := by
    simp only [laplaceTest, dotProduct_sub, hd, ← exp_add]; congr 1; ring
  have mv (i j : Fin d) : laplaceTest f (x - step i + step j) =
      laplaceTest f x * exp ((f i - f j) / N) := by
    simp only [laplaceTest, dotProduct_add, dotProduct_sub, hd, ← exp_add]
    congr 1; ring
  unfold jumps
  apply sum_congr rfl; intro i _
  change (N : ℝ) * x i * ((∑ j ∈ univ.erase i, A i j *
    (laplaceTest f (x - step i + step j) - laplaceTest f x)) + (N : ℝ) * γ / 2 *
    (laplaceTest f (x + step i) - laplaceTest f x + (laplaceTest f (x - step i) - laplaceTest f x)))
    = laplaceTest f x * x i * coeff A γ f N i
  simp only [mv, pp, mm, coeff, cosh_eq]
  have hp (j : Fin d) : A i j * (laplaceTest f x * exp ((f i - f j) / N) - laplaceTest f x) =
      laplaceTest f x * (A i j * (exp ((f i - f j) / N) - 1)) := by ring
  simp_rw [hp]; rw [← mul_sum]; ring

private lemma finite_estimate {S : Set (Fin d → ℝ)} {w : (Fin d → ℝ) → Fin d → ℝ}
    {b : ℕ → Fin d → ℝ} {a M : Fin d → ℝ} (hb : ∀ i, Tendsto (fun N ↦ b N i) atTop (𝓝 (a i)))
    (hw : ∀ x ∈ S, ∀ i, |w x i| ≤ M i) :
    (∀ ε > 0, ∀ᶠ N in atTop, ∀ x ∈ S, |(∑ i, w x i * b N i) - ∑ i, w x i * a i| < ε) ∧
    ∃ C : ℝ, ∀ N x, x ∈ S → |∑ i, w x i * b N i| ≤ C := by
  have h (x) (hx : x ∈ S) (v : Fin d → ℝ) : |∑ i, w x i * v i| ≤ ∑ i, M i * |v i| := by
    apply (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hw x hx i) (abs_nonneg _)
  have ht : Tendsto (fun N ↦ ∑ i, M i * |b N i - a i|) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum univ fun i _ ↦ ((hb i).sub_const (a i)).abs.const_mul (M i)
  obtain ⟨C, hC⟩ := (tendsto_finsetSum univ fun i _ ↦ (hb i).abs.const_mul (M i)).bddAbove_range
  refine ⟨fun ε hε ↦ ?_, ⟨C, fun N x hx ↦ (h x hx _).trans (hC (mem_range_self N))⟩⟩
  filter_upwards [ht.eventually (eventually_lt_nhds hε)] with N hN x hx
  rw [← sum_sub_distrib]; simpa only [mul_sub] using (h x hx (fun i ↦ b N i - a i)).trans_lt hN

/-- **Convergence of the branching–migration generator on exponentials.**
Let $A$ be a rate matrix on a nonempty finite type space, $\gamma>0$, and $N\ge1$. Each
particle has mass $1/N$, moves from $i$ to $j\ne i$ at rate $a_{ij}$, and gives birth or dies
at rate $N\gamma/2$ each. For $f\ge0$ and $F(x)=\exp(-\langle f,x\rangle)$, the jump generator
at each grid mass vector is $F(x)\sum_i x_i b_{N,i}$, where
$b_{N,i}=N\sum_{j\ne i}a_{ij}(e^{(f_i-f_j)/N}-1)+\gamma N^2(\cosh(f_i/N)-1)$.
It converges uniformly on the grid points of each compact subset of the nonnegative orthant
to the diffusion generator $F(x)\langle x,\gamma f^2/2-Af\rangle$. If every $f_i>0$, the
convergence is uniform over the whole grid and the jump generator is bounded uniformly in
$N$ and the mass vector. The nonempty type space and positive branching rate specify the particle
model; the algebraic estimates also hold for an empty type space or an arbitrary real coefficient.

Source: T. G. Kurtz and E. R. Rodrigues, *Poisson Representations of Branching Markov and
Measure-Valued Branching Processes*, [§3.1, particle generator, p. 13, and §3.4, exponential
tests, p. 17 of the preprint](https://arxiv.org/pdf/1104.1496#page=13), for the generators;
the compact and whole-grid uniform estimates are not stated there. -/
@[nolint unusedArguments] -- Keep the particle model's nonempty type space and positive rate.
theorem branching_migration_generator_limit [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsRateMatrix A) {γ : ℝ} (_hγ : 0 < γ) (f : Fin d → ℝ) (hf : ∀ i, 0 ≤ f i) :
    let F := laplaceTest f
    let mass := fun (N : ℕ) (k : Fin d → ℕ) (i : Fin d) ↦ (k i : ℝ) / N
    let G := fun (N : ℕ) (x : Fin d → ℝ) ↦ ∑ i, (N : ℝ) * x i *
      ((∑ j ∈ univ.erase i, A i j *
        (F (x - Pi.single i (1 / (N : ℝ)) + Pi.single j (1 / (N : ℝ))) - F x)) +
        (N : ℝ) * γ / 2 * (F (x + Pi.single i (1 / (N : ℝ))) - F x +
          (F (x - Pi.single i (1 / (N : ℝ))) - F x)))
    let b := fun (N : ℕ) (i : Fin d) ↦ (N : ℝ) *
      (∑ j ∈ univ.erase i, A i j * (exp ((f i - f j) / N) - 1)) +
        γ * (N : ℝ) ^ 2 * (cosh (f i / N) - 1)
    let L := generator (γ / 2) 0 A F
    (∀ N : ℕ, 0 < N → ∀ k : Fin d → ℕ, G N (mass N k) = F (mass N k) * (mass N k ⬝ᵥ b N)) ∧
    (∀ K : Set (Fin d → ℝ), IsCompact K → K ⊆ Set.Ici (0 : Fin d → ℝ) → ∀ ε > 0, ∀ᶠ N in atTop,
      ∀ k : Fin d → ℕ, mass N k ∈ K → |G N (mass N k) - L (mass N k)| < ε) ∧
    ((∀ i, 0 < f i) → (∀ ε > 0, ∀ᶠ N in atTop, ∀ k : Fin d → ℕ,
      |G N (mass N k) - L (mass N k)| < ε) ∧
      ∃ C : ℝ, ∀ N : ℕ, 0 < N → ∀ k : Fin d → ℕ, |G N (mass N k)| ≤ C) := by
  intro F mass G b L
  let a := branchingMechanism (γ / 2) 0 A f
  let w := fun (x : Fin d → ℝ) (i : Fin d) ↦ F x * x i
  have hg (N x) : G N x = ∑ i, w x i * b N i := factor A γ N f x
  have hl (x) : L x = ∑ i, w x i * a i := by
    rw [show L x = (x ⬝ᵥ a) * F x from generator_laplaceTest ..]
    simp only [dotProduct, sum_mul, w]; apply sum_congr rfl; intros; ring
  have hmass (N) (k : Fin d → ℕ) : mass N k ∈ Set.Ici (0 : Fin d → ℝ) := by
    intro i; change 0 ≤ (k i : ℝ) / N; positivity
  have hn (x : Fin d → ℝ) : 0 ≤ F x := (exp_pos _).le
  have hwt (x : Fin d → ℝ) (hx : x ∈ Set.Ici (0 : Fin d → ℝ)) (i : Fin d) : |w x i| = F x * x i :=
    abs_of_nonneg (mul_nonneg (hn x) (hx i))
  refine ⟨fun N _ k ↦ ?_, fun K hK hpos ↦ ?_, fun hp ↦ ?_⟩
  · rw [hg]; simp only [w, dotProduct, mul_sum]; apply sum_congr rfl; intros; ring
  · obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := id) continuous_id.continuousOn
    have hw (x) (hx : x ∈ K) (i : Fin d) : |w x i| ≤ C := by
      rw [hwt x (hpos hx)]
      have hd : 0 ≤ f ⬝ᵥ x := dotProduct_nonneg_of_nonneg hf (hpos hx)
      have hle : F x ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hd)
      calc F x * x i ≤ 1 * x i := mul_le_mul_of_nonneg_right hle (hpos hx i)
           _ ≤ C := by
             rw [one_mul]; exact (le_abs_self _).trans ((norm_le_pi_norm x i).trans (hC x hx))
    have est := (finite_estimate (w := w) (coeff_limit hA γ f) hw).1
    intro ε hε; filter_upwards [est ε hε] with N hN k hk
    rw [hg, hl]; exact hN _ hk
  · -- On an unbounded grid, the exponential itself controls each mass coordinate.
    have hw (x : Fin d → ℝ) (hx : x ∈ Set.Ici (0 : Fin d → ℝ)) (i : Fin d) : |w x i| ≤ 1 / f i := by
      rw [hwt x hx, le_div_iff₀ (hp i)]
      have hi : f i * x i ≤ f ⬝ᵥ x :=
        single_le_sum (fun j _ ↦ mul_nonneg (hf j) (hx j)) (mem_univ i)
      calc F x * x i * f i = f i * x i * exp (-(f ⬝ᵥ x)) := by dsimp [F, laplaceTest]; ring
           _ ≤ (f ⬝ᵥ x) * exp (-(f ⬝ᵥ x)) := mul_le_mul_of_nonneg_right hi (exp_pos _).le
           _ ≤ exp (-1) := mul_exp_neg_le_exp_neg_one _
           _ ≤ 1 := exp_le_one_iff.mpr (by norm_num)
    obtain ⟨est, C, hC⟩ := finite_estimate (w := w) (coeff_limit hA γ f) hw
    refine ⟨fun ε hε ↦ ?_, ⟨C, fun N _ k ↦ by rw [hg]; exact hC N _ (hmass N k)⟩⟩
    filter_upwards [est ε hε] with N hN k; rw [hg, hl]; exact hN _ (hmass N k)

end MathlibExt.Probability.MultitypeFellerDiffusion

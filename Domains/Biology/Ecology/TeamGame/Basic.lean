/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.StrategicGame
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# The function-valued team game

A team is a function `f : [0, 1] → [0, ∞)` with `∫₀¹ f > 0`: `∫_a^b f` individuals have a
competitive ability in `(a, b)`. Randomly chosen individuals of two teams compete, the stronger
replicates and the weaker dies, so the payoff to `f` against `g` is
`E[f, g] = ∫₀¹ f(x) (∫₀ˣ g - ∫ₓ¹ g) dx` (`payoff`). Teams must respect the mean competitive ability
constraint `MCA(f) = ∫₀¹ x f / ∫₀¹ f ≤ 1/2` (`meanAbility`), that is,
`w(f) = ∫₀¹ (x - 1/2) f(x) dx ≤ 0` (`mcaExcess`). In the continuous game the teams are
continuous (`IsContinuousStrategy`), in the bounded measurable game they are bounded and measurable
(`IsBoundedStrategy`). Each of finitely many teams plays against the sum of the others
(`teamGame`).

## Implementation notes

The results of this module are undocumented; the page theorem
`Domains.Biology.Ecology.TeamGame.constrainedAdaptiveDynamics` collects them:

* `isNash_continuous_iff`: in the continuous game of at least two teams, a profile is a Nash
  equilibrium exactly when every team plays a positive constant function on `[0, 1]`.
* `isNash_bounded_iff`: in the bounded measurable game of at least two teams, a profile is a Nash
  equilibrium exactly when every team plays a function equal almost everywhere on `[0, 1]` to a
  positive constant. The source identifies such strategies with elements of `L^∞[0, 1]`.

The proofs:

* Against a team `S`, the payoff is `E[f, S] = ∫₀¹ f ψ` with `ψ(x) = 2 ∫₀ˣ S - ∫₀¹ S`
  (`payoff_eq`), which is continuous and nondecreasing. Since payoffs scale with the team, at an
  equilibrium every admissible deviation `g` of team `i` has `E[g, S_i] ≤ 0` against the sum `S_i`
  of the other teams, with equality for the team's own strategy.
* Testing with tent functions near `0`, `a` and `1`, weighted so that the deviation has `w = 0`,
  and letting their width tend to `0`, gives `∫₀ᵃ S_i ≤ a ∫₀¹ S_i` for every `a`
  (`intervalIntegral_le_of_forall_payoff_nonpos`). Equality of the payoffs then gives `w(f_i) = 0`
  for every team, so `w(S_i) = 0`, which forces `∫₀ᵃ S_i = a ∫₀¹ S_i`: each `S_i`, hence the total
  and each team, is constant almost everywhere.
* The identities `∫₀¹ f(x) ∫₀ˣ g = ∫₀¹ g(y) ∫_y¹ f` (`integral_mul_integral_swap`) come from
  Fubini's theorem on the triangle.

## References

* S. Menden-Deuer, J. Rowlett, M. Nursultanov, S. Collins and T. Rynearson, "Biodiversity of
  marine microbes is safeguarded by phenotypic heterogeneity in ecological traits", PLoS ONE
  16(8) (2021), e0254799, Theorem 1.
* C.-J. Karlsson, P. Gerlee and J. Rowlett, "An adaptive dynamics framework for microbial ecology
  and evolution", Sci. Rep. 15 (2025), 24307; numbering of arXiv:2401.17090v1 (the version read):
  §2.2 and Theorem 2.2.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace Domains.Biology.Ecology.TeamGame

/-! ### The game -/

/-- **Payoff of the team game.** The payoff `E[f, g] = ∫₀¹ f(x) (∫₀ˣ g - ∫ₓ¹ g) dx` to a team
with strategy `f` against a team with strategy `g`.

Source: introduced here, for the payoff of C.-J. Karlsson, P. Gerlee and J. Rowlett, "An adaptive
dynamics framework for microbial ecology and evolution", Sci. Rep. 15 (2025), 24307; numbering of
arXiv:2401.17090v1 (the version read), §2.2, which is stated there for continuous or bounded
measurable strategies. -/
noncomputable def payoff (f g : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, f x * ((∫ y in (0 : ℝ)..x, g y) - ∫ y in x..1, g y)

/-- **Mean competitive ability.** `MCA(f) = ∫₀¹ x f(x) dx / ∫₀¹ f(x) dx`, read as `0` when
`∫₀¹ f = 0`.

Source: introduced here, for the mean competitive ability of C.-J. Karlsson, P. Gerlee and
J. Rowlett, "An adaptive dynamics framework for microbial ecology and evolution", Sci. Rep. 15
(2025), 24307; numbering of arXiv:2401.17090v1 (the version read), §2.2, Eq. (4), which is stated
there for strategies with `∫₀¹ f > 0`. -/
noncomputable def meanAbility (f : ℝ → ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..1, x * f x) / ∫ x in (0 : ℝ)..1, f x

/-- **Excess of the mean competitive ability.** `w(f) = ∫₀¹ (x - 1/2) f(x) dx`.

Source: introduced here, for the function `w` of C.-J. Karlsson, P. Gerlee and J. Rowlett, "An
adaptive dynamics framework for microbial ecology and evolution", Sci. Rep. 15 (2025), 24307;
numbering of arXiv:2401.17090v1 (the version read), §3.1, Eq. (10). -/
noncomputable def mcaExcess (f : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, (x - 1 / 2) * f x

/-- **Continuous strategy of the team game.** A function, continuous and nonnegative on `[0, 1]`,
with `∫₀¹ f > 0` and mean competitive ability at most `1/2`.

Source: introduced here, for the strategies of the continuous game of C.-J. Karlsson, P. Gerlee
and J. Rowlett, "An adaptive dynamics framework for microbial ecology and evolution", Sci. Rep. 15
(2025), 24307; numbering of arXiv:2401.17090v1 (the version read), §2.2, Eq. (4). -/
def IsContinuousStrategy (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Icc 0 1) ∧ (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x) ∧ 0 < ∫ x in (0 : ℝ)..1, f x ∧
    meanAbility f ≤ 1 / 2

/-- **Bounded measurable strategy of the team game.** A measurable function, bounded and
nonnegative on `[0, 1]`, with `∫₀¹ f > 0` and mean competitive ability at most `1/2`.

Source: introduced here, for the strategies of the bounded measurable game of C.-J. Karlsson,
P. Gerlee and J. Rowlett, "An adaptive dynamics framework for microbial ecology and evolution",
Sci. Rep. 15 (2025), 24307; numbering of arXiv:2401.17090v1 (the version read), §2.2, Eq. (4),
which is stated there for the elements of `L^∞[0, 1]`. -/
def IsBoundedStrategy (f : ℝ → ℝ) : Prop :=
  Measurable f ∧ (∃ C, ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ C) ∧ (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x) ∧
    0 < ∫ x in (0 : ℝ)..1, f x ∧ meanAbility f ≤ 1 / 2

-- A positive constant is a continuous strategy.
theorem isContinuousStrategy_const {c : ℝ} (hc : 0 < c) : IsContinuousStrategy fun _ => c := by
  refine ⟨continuousOn_const, fun _ _ => hc.le, by simp [hc], ?_⟩
  simp only [meanAbility, intervalIntegral.integral_const, intervalIntegral.integral_mul_const,
    integral_id]
  rw [div_le_iff₀ (by simp [hc])]
  norm_num

-- A positive constant is a bounded measurable strategy.
theorem isBoundedStrategy_const {c : ℝ} (hc : 0 < c) : IsBoundedStrategy fun _ => c := by
  obtain ⟨-, -, h1, h2⟩ := isContinuousStrategy_const hc
  exact ⟨measurable_const, ⟨|c|, fun _ _ => le_rfl⟩, fun _ _ => hc.le, h1, h2⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The team game.** For a class `P` of strategies containing the constant `1`, the strategic
game of teams `i ∈ ι`, each choosing a strategy in `P`, where team `i` plays against the sum of the
other teams' strategies and receives `E[f_i, ∑_{j ≠ i} f_j]`.

Source: introduced here, for the game of teams of C.-J. Karlsson, P. Gerlee and J. Rowlett, "An
adaptive dynamics framework for microbial ecology and evolution", Sci. Rep. 15 (2025), 24307;
numbering of arXiv:2401.17090v1 (the version read), §2.2, which is stated there for finitely many
teams with continuous or bounded measurable strategies. -/
noncomputable def teamGame (P : (ℝ → ℝ) → Prop) (hP : P fun _ => 1) (ι : Type*) [Fintype ι]
    [DecidableEq ι] :
    MathlibExt.GameTheory.StrategicGame ι fun _ => {f : ℝ → ℝ // P f} where
  payoff i σ := payoff (σ i) fun x => ∑ j ∈ Finset.univ.erase i, (σ j : ℝ → ℝ) x
  strategy_nonempty _ := ⟨⟨_, hP⟩⟩

/-! ### Fubini on the triangle -/

-- `∫₀¹ f(x) ∫₀ˣ g = ∫₀¹ g(y) ∫_y¹ f` for integrable `f` and `g`.
theorem integral_mul_integral_swap {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (hg : IntervalIntegrable g volume 0 1) :
    ∫ x in (0 : ℝ)..1, f x * ∫ y in (0 : ℝ)..x, g y =
      ∫ y in (0 : ℝ)..1, g y * ∫ x in y..1, f x := by
  set μ := volume.restrict (Ioc (0 : ℝ) 1)
  have hf' : Integrable f μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hf
  have hg' : Integrable g μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hg
  set T : Set (ℝ × ℝ) := {p | p.2 < p.1}
  have hT : MeasurableSet T := measurableSet_lt measurable_snd measurable_fst
  set F : ℝ × ℝ → ℝ := T.indicator fun p => f p.1 * g p.2
  have hF : Integrable F (μ.prod μ) := (hf'.mul_prod hg').indicator hT
  have hL : ∀ x ∈ Ioc (0 : ℝ) 1, f x * (∫ y in (0 : ℝ)..x, g y) = ∫ y, F (x, y) ∂μ := by
    intro x hx
    have h1 : (∫ y in (0 : ℝ)..x, g y) = ∫ y in Ioc 0 1 ∩ Iio x, g y := by
      rw [intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo,
        show Ioc (0 : ℝ) 1 ∩ Iio x = Ioo 0 x by
          ext y; simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
          constructor
          · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.le.trans hx.2⟩, h2⟩]
    rw [h1, ← setIntegral_indicator measurableSet_Iio, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y < x
    · simp [F, T, hy]
    · simp [F, T, hy]
  have hR : ∀ y ∈ Ioc (0 : ℝ) 1, g y * (∫ x in y..1, f x) = ∫ x, F (x, y) ∂μ := by
    intro y hy
    have h1 : (∫ x in y..1, f x) = ∫ x in Ioc 0 1 ∩ Ioi y, f x := by
      rw [intervalIntegral.integral_of_le hy.2,
        show Ioc (0 : ℝ) 1 ∩ Ioi y = Ioc y 1 by
          ext x; simp only [mem_inter_iff, mem_Ioc, mem_Ioi]
          constructor
          · rintro ⟨⟨-, h2⟩, h3⟩; exact ⟨h3, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨⟨hy.1.trans h1, h2⟩, h1⟩]
    rw [h1, ← setIntegral_indicator measurableSet_Ioi, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hxy : y < x
    · simp [F, T, hxy, mul_comm]
    · simp [F, T, hxy]
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_fun measurableSet_Ioc hL, setIntegral_congr_fun measurableSet_Ioc hR]
  exact integral_integral_swap hF


/-! ### Payoff identities -/

section Identities

variable {f g : ℝ → ℝ}

-- `∫₀¹` integrability passes to subintervals of `[0, 1]`.
theorem intervalIntegrable_sub {h : ℝ → ℝ} (hh : IntervalIntegrable h volume 0 1) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) : IntervalIntegrable h volume a b :=
  hh.mono_set (by
    rw [uIcc_of_le zero_le_one]
    exact uIcc_subset_Icc ha hb)

-- `∫₀ˣ g - ∫ₓ¹ g = 2 ∫₀ˣ g - ∫₀¹ g` on `[0, 1]`.
theorem integral_sub_integral_eq (hg : IntervalIntegrable g volume 0 1) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    (∫ y in (0 : ℝ)..x, g y) - ∫ y in x..1, g y =
      2 * (∫ y in (0 : ℝ)..x, g y) - ∫ y in (0 : ℝ)..1, g y := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_sub hg ⟨le_rfl, zero_le_one⟩ hx)
    (intervalIntegrable_sub hg hx ⟨zero_le_one, le_rfl⟩)]
  ring

-- The payoff against `g` is `∫₀¹ f ψ` with `ψ(x) = 2 ∫₀ˣ g - ∫₀¹ g`.
theorem payoff_eq (hg : IntervalIntegrable g volume 0 1) :
    payoff f g =
      ∫ x in (0 : ℝ)..1, f x * (2 * (∫ y in (0 : ℝ)..x, g y) - ∫ y in (0 : ℝ)..1, g y) := by
  unfold payoff
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le zero_le_one] at hx
  simp only [integral_sub_integral_eq hg hx]

-- The function `ψ` is continuous on `[0, 1]`.
theorem continuousOn_payoffWeight (hg : IntervalIntegrable g volume 0 1) :
    ContinuousOn (fun x => 2 * (∫ y in (0 : ℝ)..x, g y) - ∫ y in (0 : ℝ)..1, g y) (Icc 0 1) := by
  have h := intervalIntegral.continuousOn_primitive_interval' hg (left_mem_uIcc (a := (0 : ℝ)))
  rw [uIcc_of_le zero_le_one] at h
  exact (continuousOn_const.mul h).sub continuousOn_const

-- Against a constant team `c`, the payoff is `2 c w(f)`.
theorem payoff_const_right (c : ℝ) (f : ℝ → ℝ) :
    payoff f (fun _ => c) = 2 * c * mcaExcess f := by
  rw [payoff_eq intervalIntegrable_const, mcaExcess, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  ring

-- The payoff scales with the first team.
theorem payoff_smul_left (t : ℝ) (f g : ℝ → ℝ) : payoff (fun x => t * f x) g = t * payoff f g := by
  unfold payoff
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext x
  ring

-- `MCA ≤ 1/2` exactly when `w ≤ 0`, for a positive mass.
theorem meanAbility_le_iff (hf : IntervalIntegrable f volume 0 1)
    (h0 : 0 < ∫ x in (0 : ℝ)..1, f x) : meanAbility f ≤ 1 / 2 ↔ mcaExcess f ≤ 0 := by
  have hx : IntervalIntegrable (fun x => x * f x) volume 0 1 :=
    hf.continuousOn_mul continuousOn_id
  have hw : mcaExcess f = (∫ x in (0 : ℝ)..1, x * f x) - 1 / 2 * ∫ x in (0 : ℝ)..1, f x := by
    rw [mcaExcess, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hx
      (hf.const_mul _)]
    refine intervalIntegral.integral_congr fun x _ => ?_
    ring
  rw [meanAbility, div_le_iff₀ h0, hw, sub_nonpos]

end Identities

/-! ### Tent functions -/

-- The tent function on the base `[c, c + ε]`.
noncomputable def tent (c ε x : ℝ) : ℝ := max 0 (min (x - c) (c + ε - x))

-- The tent function is continuous.
theorem continuous_tent (c ε : ℝ) : Continuous (tent c ε) :=
  continuous_const.max
    ((continuous_id.sub continuous_const).min (continuous_const.sub continuous_id))

-- The tent function is nonnegative.
theorem tent_nonneg (c ε x : ℝ) : 0 ≤ tent c ε x := le_max_left _ _

-- The tent function vanishes left of its support.
theorem tent_eq_zero_of_le {c ε x : ℝ} (h : x ≤ c) : tent c ε x = 0 :=
  max_eq_left (min_le_of_left_le (by linarith))

-- The tent function vanishes right of its support.
theorem tent_eq_zero_of_ge {c ε x : ℝ} (h : c + ε ≤ x) : tent c ε x = 0 :=
  max_eq_left (min_le_of_right_le (by linarith))

-- For `k` on `[c, c + ε]` at least `m`, the weighted value `k x * tent c ε x` is at least
-- `m * tent c ε x`.
theorem mul_tent_ge {c ε m : ℝ} {k : ℝ → ℝ} (hk : ∀ x ∈ Icc c (c + ε), m ≤ k x) (x : ℝ) :
    m * tent c ε x ≤ k x * tent c ε x := by
  by_cases h1 : x ≤ c
  · rw [tent_eq_zero_of_le h1]; simp
  by_cases h2 : c + ε ≤ x
  · rw [tent_eq_zero_of_ge h2]; simp
  push Not at h1 h2
  exact mul_le_mul_of_nonneg_right (hk x ⟨h1.le, h2.le⟩) (tent_nonneg _ _ _)

-- An upper bound of `k` on the support bounds its product with the tent function.
theorem mul_tent_le {c ε m : ℝ} {k : ℝ → ℝ} (hk : ∀ x ∈ Icc c (c + ε), k x ≤ m) (x : ℝ) :
    k x * tent c ε x ≤ m * tent c ε x := by
  have := mul_tent_ge (k := fun x => -k x) (m := -m) (fun x hx => neg_le_neg (hk x hx)) x
  linarith

-- A tent function supported in `[0, 1]` has positive integral.
theorem integral_tent_pos {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 < ε) (hcε : c + ε ≤ 1) :
    0 < ∫ x in (0 : ℝ)..1, tent c ε x := by
  have hpos : 0 < ∫ x in c..c + ε, tent c ε x := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      ((continuous_tent c ε).intervalIntegrable _ _) (fun x hx => ?_) (by linarith)
    exact lt_max_of_lt_right (lt_min (by linarith [hx.1]) (by linarith [hx.2]))
  refine hpos.trans_le (intervalIntegral.integral_mono_interval hc (by linarith) hcε
    (Eventually.of_forall fun x => tent_nonneg c ε x)
    ((continuous_tent c ε).intervalIntegrable _ _))

/-! ### Best responses against a team -/

-- **Best responses force a cumulative bound.** If no continuous admissible team `g` with
-- `w(g) = 0` has a positive payoff against an integrable team `S ≥ 0`, then
-- `∫₀ᵃ S ≤ a ∫₀¹ S` for every `a ∈ [0, 1]`.
theorem intervalIntegral_le_of_forall_payoff_nonpos {S : ℝ → ℝ}
    (hS : IntervalIntegrable S volume 0 1) (hS0 : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ S x)
    (h : ∀ g : ℝ → ℝ, Continuous g → (∀ x, 0 ≤ g x) → 0 < ∫ x in (0 : ℝ)..1, g x →
      mcaExcess g = 0 → payoff g S ≤ 0) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    ∫ y in (0 : ℝ)..a, S y ≤ a * ∫ y in (0 : ℝ)..1, S y := by
  set Φ : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..x, S y with hΦ
  set σ := Φ 1 with hσ
  set ψ : ℝ → ℝ := fun x => 2 * Φ x - σ with hψ
  have hψc : ContinuousOn ψ (Icc 0 1) := continuousOn_payoffWeight hS
  have hΦmono : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, x ≤ y → Φ x ≤ Φ y := by
    intro x hx y hy hxy
    have := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_sub hS ⟨le_rfl, zero_le_one⟩ hx) (intervalIntegrable_sub hS hx hy)
    have h0 : 0 ≤ ∫ t in x..y, S t := intervalIntegral.integral_nonneg hxy fun t ht =>
      hS0 t ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩
    simp only [hΦ]
    linarith
  have hσ0 : 0 ≤ σ := by
    have := hΦmono 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩ zero_le_one
    simpa [hσ, hΦ] using this
  have hψ0 : ψ 0 = -σ := by simp [hψ, hΦ]
  rcases eq_or_lt_of_le ha.1 with ha0 | ha0
  · rw [← ha0]; simp
  rcases eq_or_lt_of_le ha.2 with ha1 | ha1
  · rw [ha1, one_mul]
  -- the key inequality for small `ε`
  have key : ∀ ε, 0 < ε → ε < a → ε < 1 - a → ε < 1 / 4 →
      ψ a + ψ (1 - ε) ≤ (a + ε) * σ / (1 / 2 - ε) := by
    intro ε hε hεa hε1 hε4
    set u := tent a ε
    set v₀ := tent 0 ε
    set v₁ := tent (1 - ε) ε
    have hIcc : ∀ x ∈ uIcc (0 : ℝ) 1, x ∈ Icc (0 : ℝ) 1 := fun x hx => by
      rwa [uIcc_of_le zero_le_one] at hx
    have hint : ∀ k : ℝ → ℝ, ContinuousOn k (Icc 0 1) →
        IntervalIntegrable k volume 0 1 := fun k hk =>
      (hk.mono fun x hx => hIcc x hx).intervalIntegrable
    have hcu := continuous_tent a ε
    have hc0 := continuous_tent 0 ε
    have hc1 := continuous_tent (1 - ε) ε
    set mu := ∫ x in (0 : ℝ)..1, u x
    set m0 := ∫ x in (0 : ℝ)..1, v₀ x
    set m1 := ∫ x in (0 : ℝ)..1, v₁ x
    have hmu : 0 < mu := integral_tent_pos ha0.le hε (by linarith)
    have hm0 : 0 < m0 := integral_tent_pos le_rfl hε (by linarith)
    have hm1 : 0 < m1 := integral_tent_pos (by linarith) hε (by linarith)
    set Wu := ∫ x in (0 : ℝ)..1, (x - 1 / 2) * u x
    set W0 := ∫ x in (0 : ℝ)..1, (x - 1 / 2) * v₀ x
    set W1 := ∫ x in (0 : ℝ)..1, (x - 1 / 2) * v₁ x
    -- bounds on the moments
    have hmono : ∀ k₁ k₂ : ℝ → ℝ, Continuous k₁ → Continuous k₂ → (∀ x, k₁ x ≤ k₂ x) →
        (∫ x in (0 : ℝ)..1, k₁ x) ≤ ∫ x in (0 : ℝ)..1, k₂ x := fun k₁ k₂ h₁ h₂ hle =>
      intervalIntegral.integral_mono_on zero_le_one (h₁.intervalIntegrable _ _)
        (h₂.intervalIntegrable _ _) fun x _ => hle x
    have hWu1 : (a - 1 / 2) * mu ≤ Wu := by
      rw [← intervalIntegral.integral_const_mul]
      exact hmono _ _ (by fun_prop) (by fun_prop) fun x =>
        mul_tent_ge (k := fun y => y - 1 / 2) (m := a - 1 / 2)
          (fun y hy => by linarith [hy.1]) x
    have hWu2 : Wu ≤ (a + ε - 1 / 2) * mu := by
      rw [← intervalIntegral.integral_const_mul]
      exact hmono _ _ (by fun_prop) (by fun_prop) fun x =>
        mul_tent_le (k := fun y => y - 1 / 2) (m := a + ε - 1 / 2)
          (fun y hy => by linarith [hy.2]) x
    have hW0 : W0 ≤ (ε - 1 / 2) * m0 := by
      rw [← intervalIntegral.integral_const_mul]
      exact hmono _ _ (by fun_prop) (by fun_prop) fun x =>
        mul_tent_le (k := fun y => y - 1 / 2) (m := ε - 1 / 2)
          (fun y hy => by linarith [hy.2]) x
    have hW1 : (1 / 2 - ε) * m1 ≤ W1 := by
      rw [← intervalIntegral.integral_const_mul]
      exact hmono _ _ (by fun_prop) (by fun_prop) fun x =>
        mul_tent_ge (k := fun y => y - 1 / 2) (m := 1 / 2 - ε)
          (fun y hy => by linarith [hy.1]) x
    have hW1' : W1 ≤ 1 / 2 * m1 := by
      rw [← intervalIntegral.integral_const_mul]
      exact hmono _ _ (by fun_prop) (by fun_prop) fun x =>
        mul_tent_le (k := fun y => y - 1 / 2) (m := 1 / 2)
          (fun y hy => by linarith [hy.2]) x
    -- the weighted values of `ψ`
    have hmonoψ : ∀ c, 0 ≤ c → c + ε ≤ 1 → ψ c * ∫ x in (0 : ℝ)..1, tent c ε x ≤
        ∫ x in (0 : ℝ)..1, ψ x * tent c ε x := by
      intro c hc hcε
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on zero_le_one
        ((continuous_tent c ε).intervalIntegrable _ _ |>.const_mul _)
        (hint _ (hψc.mul (continuous_tent c ε).continuousOn)) fun x hx => ?_
      by_cases h1 : x ≤ c
      · rw [tent_eq_zero_of_le h1]; simp
      by_cases h2 : c + ε ≤ x
      · rw [tent_eq_zero_of_ge h2]; simp
      push Not at h1 h2
      refine mul_le_mul_of_nonneg_right ?_ (tent_nonneg _ _ _)
      simp only [hψ]
      have := hΦmono c ⟨hc, by linarith⟩ x hx h1.le
      linarith
    have hΨu := hmonoψ a ha0.le (by linarith)
    have hΨ0 := hmonoψ 0 le_rfl (by linarith)
    have hΨ1 := hmonoψ (1 - ε) (by linarith) (by linarith)
    rw [hψ0] at hΨ0
    -- the test team
    set B := Wu / mu + W1 / m1 with hB
    have hBpos : a - ε ≤ B := by
      have h1 : a - 1 / 2 ≤ Wu / mu := by rw [le_div_iff₀ hmu]; exact hWu1
      have h2 : 1 / 2 - ε ≤ W1 / m1 := by rw [le_div_iff₀ hm1]; exact hW1
      linarith
    have hBle : B ≤ a + ε := by
      have h1 : Wu / mu ≤ a + ε - 1 / 2 := by rw [div_le_iff₀ hmu]; exact hWu2
      have h2 : W1 / m1 ≤ 1 / 2 := by rw [div_le_iff₀ hm1]; exact hW1'
      linarith
    have hW0neg : 0 < -W0 := by nlinarith
    set α₀ := B / -W0 with hα₀
    have hα₀0 : 0 ≤ α₀ := div_nonneg (by linarith) hW0neg.le
    set g : ℝ → ℝ := fun x => α₀ * v₀ x + u x / mu + v₁ x / m1 with hg
    have hgc : Continuous g := by fun_prop
    have hg0 : ∀ x, 0 ≤ g x := fun x => by
      have := tent_nonneg 0 ε x
      have := tent_nonneg a ε x
      have := tent_nonneg (1 - ε) ε x
      positivity
    have hlin : ∀ k : ℝ → ℝ, ContinuousOn k (Icc 0 1) →
        (∫ x in (0 : ℝ)..1, g x * k x) = α₀ * (∫ x in (0 : ℝ)..1, k x * v₀ x) +
          (∫ x in (0 : ℝ)..1, k x * u x) / mu + (∫ x in (0 : ℝ)..1, k x * v₁ x) / m1 := by
      intro k hk
      have i0 : IntervalIntegrable (fun x => k x * v₀ x) volume 0 1 :=
        hint _ (hk.mul hc0.continuousOn)
      have iu : IntervalIntegrable (fun x => k x * u x) volume 0 1 :=
        hint _ (hk.mul hcu.continuousOn)
      have i1 : IntervalIntegrable (fun x => k x * v₁ x) volume 0 1 :=
        hint _ (hk.mul hc1.continuousOn)
      have e : (fun x => g x * k x) =
          fun x => α₀ * (k x * v₀ x) + k x * u x / mu + k x * v₁ x / m1 := by
        funext x
        simp only [hg]
        ring
      rw [e, intervalIntegral.integral_add ((i0.const_mul _).add (iu.div_const _))
        (i1.div_const _), intervalIntegral.integral_add (i0.const_mul _) (iu.div_const _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
        intervalIntegral.integral_div]
    have hgint : 0 < ∫ x in (0 : ℝ)..1, g x := by
      have := hlin (fun _ => 1) continuousOn_const
      simp only [mul_one, one_mul] at this
      rw [this, div_self hmu.ne', div_self hm1.ne']
      have : 0 ≤ α₀ * m0 := mul_nonneg hα₀0 hm0.le
      linarith
    have hgw : mcaExcess g = 0 := by
      have h1 := hlin (fun x => x - 1 / 2) (by fun_prop)
      have h2 : mcaExcess g = ∫ x in (0 : ℝ)..1, g x * (x - 1 / 2) := by
        rw [mcaExcess]
        refine intervalIntegral.integral_congr fun x _ => ?_
        ring
      have h3 : α₀ * W0 = -B := by
        have hW0ne : W0 ≠ 0 := fun h0 => by rw [h0] at hW0neg; simp at hW0neg
        rw [hα₀, div_mul_eq_mul_div, div_neg, mul_div_cancel_right₀ _ hW0ne]
      rw [h2, h1]
      change α₀ * W0 + Wu / mu + W1 / m1 = 0
      linarith
    have hpay := h g hgc hg0 hgint hgw
    rw [payoff_eq hS, hlin ψ hψc] at hpay
    -- conclude
    have e1 : ψ a ≤ (∫ x in (0 : ℝ)..1, ψ x * u x) / mu := by
      rw [le_div_iff₀ hmu]; linarith
    have e2 : ψ (1 - ε) ≤ (∫ x in (0 : ℝ)..1, ψ x * v₁ x) / m1 := by
      rw [le_div_iff₀ hm1]; linarith
    have e3 : -σ * m0 ≤ ∫ x in (0 : ℝ)..1, ψ x * v₀ x := hΨ0
    have e4 : α₀ * m0 ≤ (a + ε) / (1 / 2 - ε) := by
      rw [hα₀, div_mul_eq_mul_div, div_le_div_iff₀ hW0neg (by linarith)]
      have : (1 / 2 - ε) * m0 ≤ -W0 := by linarith
      nlinarith
    have e5 : ψ a + ψ (1 - ε) ≤ α₀ * m0 * σ := by nlinarith
    calc ψ a + ψ (1 - ε) ≤ α₀ * m0 * σ := e5
      _ ≤ (a + ε) / (1 / 2 - ε) * σ := mul_le_mul_of_nonneg_right e4 hσ0
      _ = (a + ε) * σ / (1 / 2 - ε) := by ring
  -- the limit `ε → 0⁺`
  have hε₀ : 0 < min (min a (1 - a)) (1 / 4) := lt_min (lt_min ha0 (by linarith)) (by norm_num)
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ψ a + ψ (1 - ε) ≤ (a + ε) * σ / (1 / 2 - ε) := by
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
    exact key ε hε.1 (hε.2.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      (hε.2.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      (hε.2.trans_le (min_le_right _ _))
  have hL : Tendsto (fun ε => ψ a + ψ (1 - ε)) (𝓝[>] 0) (𝓝 (ψ a + ψ 1)) := by
    refine tendsto_const_nhds.add ?_
    have hc : ContinuousWithinAt ψ (Icc 0 1) 1 := hψc 1 ⟨zero_le_one, le_rfl⟩
    have hmap : Tendsto (fun ε : ℝ => 1 - ε) (𝓝[>] 0) (𝓝[Icc 0 1] 1) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have : Tendsto (fun ε : ℝ => 1 - ε) (𝓝 0) (𝓝 (1 - 0)) :=
          (continuous_const.sub continuous_id).tendsto 0
        rw [sub_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
        exact ⟨by linarith [hε.2], by linarith [hε.1]⟩
    exact hc.tendsto.comp hmap
  have hR : Tendsto (fun ε => (a + ε) * σ / (1 / 2 - ε)) (𝓝[>] 0)
      (𝓝 ((a + 0) * σ / (1 / 2 - 0))) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact ((tendsto_const_nhds.add tendsto_id).mul tendsto_const_nhds).div
      (tendsto_const_nhds.sub tendsto_id) (by norm_num)
  have hlim := le_of_tendsto_of_tendsto hL hR hev
  simp only [hψ, hΦ, hσ, add_zero, sub_zero] at hlim
  have : ∫ y in (0 : ℝ)..1, S y = Φ 1 := rfl
  linarith


/-! ### Almost-everywhere congruence -/

section Congr

variable {f g : ℝ → ℝ}

-- Interval integrals inside `[0, 1]` see a function only up to null sets of `[0, 1]`.
theorem intervalIntegral_congr_of_ae {h h' : ℝ → ℝ}
    (hh : ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), h x = h' x) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    ∫ x in a..b, h x = ∫ x in a..b, h' x := by
  refine intervalIntegral.integral_congr_ae ?_
  rw [ae_restrict_iff' measurableSet_Icc] at hh
  filter_upwards [hh] with x hx hxab
  exact hx (uIcc_subset_Icc ha hb (uIoc_subset_uIcc hxab))

-- The payoff sees its second argument only up to null sets of `[0, 1]`.
theorem payoff_congr_right {g' : ℝ → ℝ} (hg : ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), g x = g' x) :
    payoff f g = payoff f g' := by
  unfold payoff
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le zero_le_one] at hx
  simp only [intervalIntegral_congr_of_ae hg ⟨le_rfl, zero_le_one⟩ hx,
    intervalIntegral_congr_of_ae hg hx ⟨zero_le_one, le_rfl⟩]

-- The payoff sees its first argument only up to null sets of `[0, 1]`.
theorem payoff_congr_left {f' : ℝ → ℝ} (hf : ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), f x = f' x) :
    payoff f g = payoff f' g :=
  intervalIntegral_congr_of_ae (by filter_upwards [hf] with x hx; rw [hx]) ⟨le_rfl, zero_le_one⟩
    ⟨zero_le_one, le_rfl⟩

-- `w` sees its argument only up to null sets of `[0, 1]`.
theorem mcaExcess_congr {f' : ℝ → ℝ} (hf : ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), f x = f' x) :
    mcaExcess f = mcaExcess f' :=
  intervalIntegral_congr_of_ae (by filter_upwards [hf] with x hx; rw [hx]) ⟨le_rfl, zero_le_one⟩
    ⟨zero_le_one, le_rfl⟩

-- Constants have `w = 0`.
theorem mcaExcess_const (c : ℝ) : mcaExcess (fun _ => c) = 0 := by
  rw [mcaExcess]
  have h : (fun x : ℝ => (x - 1 / 2) * c) = fun x => c * x - c / 2 := by funext x; ring
  have hi : IntervalIntegrable (fun x : ℝ => c * x) volume 0 1 :=
    (continuous_const.mul continuous_id').intervalIntegrable _ _
  rw [h, intervalIntegral.integral_sub hi intervalIntegrable_const,
    intervalIntegral.integral_const_mul, integral_id]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  ring

end Congr

/-! ### Equilibria -/

-- A class of strategies: integrable, nonnegative, with positive mass and `w ≤ 0`, closed under
-- positive multiples, and containing every continuous nonnegative function with positive mass
-- and `w ≤ 0`.
def IsStrategyClass (P : (ℝ → ℝ) → Prop) : Prop :=
  (∀ f, P f → IntervalIntegrable f volume 0 1 ∧ (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x) ∧
    0 < (∫ x in (0 : ℝ)..1, f x) ∧ mcaExcess f ≤ 0) ∧
  (∀ f, P f → ∀ t : ℝ, 0 < t → P fun x => t * f x) ∧
  (∀ g : ℝ → ℝ, Continuous g → (∀ x, 0 ≤ g x) → 0 < (∫ x in (0 : ℝ)..1, g x) →
    mcaExcess g ≤ 0 → P g)

-- The continuous strategies form a strategy class.
theorem isStrategyClass_continuous : IsStrategyClass IsContinuousStrategy := by
  refine ⟨fun f ⟨hc, h0, hm, hw⟩ => ?_, fun f ⟨hc, h0, hm, hw⟩ t ht => ?_,
    fun g hc h0 hm hw => ?_⟩
  · have hi : IntervalIntegrable f volume 0 1 :=
      (hc.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
    exact ⟨hi, h0, hm, (meanAbility_le_iff hi hm).1 hw⟩
  · have hi : IntervalIntegrable f volume 0 1 :=
      (hc.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
    have hm' : 0 < ∫ x in (0 : ℝ)..1, t * f x := by
      rw [intervalIntegral.integral_const_mul]; positivity
    refine ⟨continuousOn_const.mul hc, fun x hx => mul_nonneg ht.le (h0 x hx), hm',
      (meanAbility_le_iff (hi.const_mul t) hm').2 ?_⟩
    have : mcaExcess (fun x => t * f x) = t * mcaExcess f := by
      rw [mcaExcess, mcaExcess, ← intervalIntegral.integral_const_mul]
      congr 1; funext x; ring
    rw [this]
    exact mul_nonpos_of_nonneg_of_nonpos ht.le ((meanAbility_le_iff hi hm).1 hw)
  · exact ⟨hc.continuousOn, fun x _ => h0 x, hm,
      (meanAbility_le_iff (hc.intervalIntegrable _ _) hm).2 hw⟩

-- The bounded measurable strategies form a strategy class.
theorem isStrategyClass_bounded : IsStrategyClass IsBoundedStrategy := by
  refine ⟨fun f ⟨hmeas, ⟨C, hC⟩, h0, hm, hw⟩ => ?_, fun f ⟨hmeas, ⟨C, hC⟩, h0, hm, hw⟩ t ht => ?_,
    fun g hc h0 hm hw => ?_⟩
  · have hi : IntervalIntegrable f volume 0 1 := by
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2 ?_
      refine Measure.integrableOn_of_bounded (M := C) (measure_Icc_lt_top.ne)
        hmeas.aestronglyMeasurable ?_
      rw [ae_restrict_iff' measurableSet_Icc]
      exact Eventually.of_forall fun x hx => by rw [Real.norm_eq_abs]; exact hC x hx
    exact ⟨hi, h0, hm, (meanAbility_le_iff hi hm).1 hw⟩
  · have hi : IntervalIntegrable f volume 0 1 := by
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2 ?_
      refine Measure.integrableOn_of_bounded (M := C) (measure_Icc_lt_top.ne)
        hmeas.aestronglyMeasurable ?_
      rw [ae_restrict_iff' measurableSet_Icc]
      exact Eventually.of_forall fun x hx => by rw [Real.norm_eq_abs]; exact hC x hx
    have hm' : 0 < ∫ x in (0 : ℝ)..1, t * f x := by
      rw [intervalIntegral.integral_const_mul]; positivity
    refine ⟨measurable_const.mul hmeas, ⟨t * C, fun x hx => ?_⟩,
      fun x hx => mul_nonneg ht.le (h0 x hx), hm', (meanAbility_le_iff (hi.const_mul t) hm').2 ?_⟩
    · rw [abs_mul, abs_of_pos ht]; exact mul_le_mul_of_nonneg_left (hC x hx) ht.le
    have : mcaExcess (fun x => t * f x) = t * mcaExcess f := by
      rw [mcaExcess, mcaExcess, ← intervalIntegral.integral_const_mul]
      congr 1; funext x; ring
    rw [this]
    exact mul_nonpos_of_nonneg_of_nonpos ht.le ((meanAbility_le_iff hi hm).1 hw)
  · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc.continuousOn (s := Icc 0 1))
    exact ⟨hc.measurable, ⟨M, fun x hx => by rw [← Real.norm_eq_abs]; exact hM x hx⟩,
      fun x _ => h0 x, hm, (meanAbility_le_iff (hc.intervalIntegrable _ _) hm).2 hw⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

-- The payoff of a unilateral deviation.
theorem teamGame_payoff_update {P : (ℝ → ℝ) → Prop} (h1 : P fun _ => 1)
    (σ : ι → {f : ℝ → ℝ // P f}) (i : ι) (t : {f : ℝ → ℝ // P f}) :
    (teamGame P h1 ι).payoff i (Function.update σ i t) =
      payoff t fun x => ∑ j ∈ Finset.univ.erase i, (σ j : ℝ → ℝ) x := by
  simp only [teamGame, Function.update_self]
  congr 1
  funext x
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

-- **Nash equilibria of the team game for a class of strategies.** For a class of strategies
-- that are integrable, nonnegative, of positive mass and with `w ≤ 0`, closed under positive
-- multiples and containing the continuous ones, a profile of at least two teams is a Nash
-- equilibrium exactly when every team plays a function equal almost everywhere on `[0, 1]` to a
-- positive constant.
theorem isNash_iff_ae_const {P : (ℝ → ℝ) → Prop} (hP : IsStrategyClass P) (h1 : P fun _ => 1)
    [Nontrivial ι] (σ : ι → {f : ℝ → ℝ // P f}) :
    (teamGame P h1 ι).IsNash σ ↔
      ∀ i, ∃ c > 0, ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), (σ i : ℝ → ℝ) x = c := by
  obtain ⟨hP1, hP2, hP3⟩ := hP
  set S : ι → ℝ → ℝ := fun i x => ∑ j ∈ Finset.univ.erase i, (σ j : ℝ → ℝ) x with hSdef
  have hσi : ∀ j, IntervalIntegrable (σ j : ℝ → ℝ) volume 0 1 := fun j => (hP1 _ (σ j).2).1
  have hSfun : ∀ i, S i = ∑ j ∈ Finset.univ.erase i, (σ j : ℝ → ℝ) := fun i => by
    funext x; simp only [hSdef, Finset.sum_apply]
  have hSi : ∀ i, IntervalIntegrable (S i) volume 0 1 := fun i => by
    rw [hSfun]; exact IntervalIntegrable.sum _ fun j _ => hσi j
  have hS0 : ∀ i, ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ S i x := fun i x hx =>
    Finset.sum_nonneg fun j _ => (hP1 _ (σ j).2).2.1 x hx
  have hSmass : ∀ i, (∫ x in (0 : ℝ)..1, S i x) =
      ∑ j ∈ Finset.univ.erase i, ∫ x in (0 : ℝ)..1, (σ j : ℝ → ℝ) x := fun i =>
    intervalIntegral.integral_finsetSum fun j _ => hσi j
  have hSpos : ∀ i, 0 < ∫ x in (0 : ℝ)..1, S i x := fun i => by
    rw [hSmass]
    obtain ⟨j, hj⟩ := exists_ne i
    exact Finset.sum_pos' (fun k _ => ((hP1 _ (σ k).2).2.2.1).le)
      ⟨j, Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩, (hP1 _ (σ j).2).2.2.1⟩
  have hSw : ∀ i, mcaExcess (S i) = ∑ j ∈ Finset.univ.erase i, mcaExcess (σ j : ℝ → ℝ) :=
    fun i => by
      simp only [mcaExcess, hSdef, Finset.mul_sum]
      exact intervalIntegral.integral_finsetSum fun j _ =>
        (hσi j).continuousOn_mul (by fun_prop)
  constructor
  · intro hN
    rw [MathlibExt.GameTheory.StrategicGame.isNash_iff_update_le] at hN
    have hdev : ∀ i (g : ℝ → ℝ), P g → payoff g (S i) ≤ payoff (σ i) (S i) := fun i g hg => by
      have h := hN i ⟨g, hg⟩
      rwa [teamGame_payoff_update] at h
    -- the equilibrium payoff is `0`, and no deviation gains
    have hE : ∀ i, payoff (σ i) (S i) = 0 := fun i => by
      have h2 := hdev i _ (hP2 _ (σ i).2 2 two_pos)
      have h3 := hdev i _ (hP2 _ (σ i).2 (1 / 2) one_half_pos)
      rw [payoff_smul_left] at h2 h3
      linarith
    have hnp : ∀ i (g : ℝ → ℝ), P g → payoff g (S i) ≤ 0 := fun i g hg =>
      (hdev i g hg).trans (hE i).le
    -- the cumulative bound
    have hcum : ∀ i, ∀ a ∈ Icc (0 : ℝ) 1,
        ∫ y in (0 : ℝ)..a, S i y ≤ a * ∫ y in (0 : ℝ)..1, S i y := fun i a ha =>
      intervalIntegral_le_of_forall_payoff_nonpos (hSi i) (hS0 i)
        (fun g hc h0 hm hw => hnp i g (hP3 g hc h0 hm hw.le)) ha
    -- every team has `w = 0`
    have hw0 : ∀ i, mcaExcess (σ i : ℝ → ℝ) = 0 := fun i => by
      set σi := ∫ y in (0 : ℝ)..1, S i y
      have hle : payoff (σ i) (S i) ≤ payoff (σ i) (fun _ => σi) := by
        rw [payoff_eq (hSi i), payoff_eq intervalIntegrable_const]
        have hu : ∀ x ∈ uIcc (0 : ℝ) 1, x ∈ Icc (0 : ℝ) 1 := fun x hx => by
          rwa [uIcc_of_le zero_le_one] at hx
        refine intervalIntegral.integral_mono_on zero_le_one
          ((hσi i).mul_continuousOn ((continuousOn_payoffWeight (hSi i)).mono hu))
          ((hσi i).mul_continuousOn
            ((continuousOn_payoffWeight (intervalIntegrable_const (c := σi))).mono hu))
          fun x hx => mul_le_mul_of_nonneg_left ?_ ((hP1 _ (σ i).2).2.1 x hx)
        have := hcum i x hx
        simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
        linarith
      rw [hE, payoff_const_right] at hle
      have hpos := hSpos i
      have : 0 ≤ mcaExcess (σ i : ℝ → ℝ) := by
        by_contra! hneg
        have : 2 * σi * mcaExcess (σ i : ℝ → ℝ) < 0 :=
          mul_neg_of_pos_of_neg (by positivity) hneg
        linarith
      exact le_antisymm (hP1 _ (σ i).2).2.2.2 this
    -- so every `S i` is constant
    have hSconst : ∀ i, ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)),
        S i x = ∫ y in (0 : ℝ)..1, S i y := fun i => by
      set σi := ∫ y in (0 : ℝ)..1, S i y
      set D : ℝ → ℝ := fun a => a * σi - ∫ y in (0 : ℝ)..a, S i y
      have hprim : ContinuousOn (fun a => ∫ y in (0 : ℝ)..a, S i y) (uIcc 0 1) :=
        intervalIntegral.continuousOn_primitive_interval' (hSi i) (left_mem_uIcc (a := (0 : ℝ)))
      have hDc : ContinuousOn D (Icc 0 1) := by
        rw [uIcc_of_le zero_le_one] at hprim
        exact (continuousOn_id.mul continuousOn_const).sub hprim
      have hD0 : ∀ a ∈ Icc (0 : ℝ) 1, 0 ≤ D a := fun a ha => by
        have := hcum i a ha; simp only [D]; linarith
      have hDint : ∫ a in (0 : ℝ)..1, D a = 0 := by
        have hswap := integral_mul_integral_swap (f := fun _ => (1 : ℝ)) intervalIntegrable_const
          (hSi i)
        simp only [one_mul, intervalIntegral.integral_const, smul_eq_mul, mul_one] at hswap
        have hw : mcaExcess (S i) = 0 := by
          rw [hSw]; exact Finset.sum_eq_zero fun j _ => hw0 j
        have hD : ∫ a in (0 : ℝ)..1, D a =
            (∫ a in (0 : ℝ)..1, a * σi) - ∫ a in (0 : ℝ)..1, ∫ y in (0 : ℝ)..a, S i y :=
          intervalIntegral.integral_sub
            ((continuous_id.mul continuous_const).intervalIntegrable _ _)
            hprim.intervalIntegrable
        rw [hD, hswap, intervalIntegral.integral_mul_const, integral_id]
        have hyS : IntervalIntegrable (fun y => y * S i y) volume 0 1 :=
          (hSi i).continuousOn_mul (continuousOn_id' _)
        have h2 : ∫ y in (0 : ℝ)..1, S i y * (1 - y) =
            σi - ∫ y in (0 : ℝ)..1, y * S i y := by
          rw [← intervalIntegral.integral_sub (hSi i) hyS]
          refine intervalIntegral.integral_congr fun x _ => ?_
          ring
        have h3 : mcaExcess (S i) = (∫ y in (0 : ℝ)..1, y * S i y) - 1 / 2 * σi := by
          rw [mcaExcess, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
            hyS ((hSi i).const_mul _)]
          refine intervalIntegral.integral_congr fun x _ => ?_
          ring
        rw [h2]
        linarith
      -- `D = 0` on `[0, 1]`
      have hDae : D =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun _ => 0 := by
        have h := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae zero_le_one
          (by
            rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
            exact Eventually.of_forall fun x hx => hD0 x (Ioc_subset_Icc_self hx))
          ((hDc.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable)).1 hDint
        rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
        exact h
      have hDeq : EqOn D (fun _ => 0) (Icc 0 1) :=
        Measure.eqOn_Icc_of_ae_eq volume zero_ne_one hDae hDc continuousOn_const
      -- differentiate
      have hderiv := IntervalIntegrable.ae_hasDerivAt_integral (hSi i)
      rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm, ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [hderiv] with x hx hxI
      have hxu : x ∈ uIcc (0 : ℝ) 1 := by
        rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self hxI
      have h1 := hx hxu 0 left_mem_uIcc
      have h2 : HasDerivAt (fun y => ∫ t in (0 : ℝ)..y, S i t) σi x := by
        have hlin : HasDerivAt (fun y : ℝ => y * σi) σi x := by
          simpa using (hasDerivAt_id x).mul_const σi
        refine hlin.congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hxI.1 hxI.2] with y hy
        have := hDeq (Ioo_subset_Icc_self hy)
        simp only [D] at this
        linarith
      exact h1.unique h2
    -- the total and each team are constant
    set n := Fintype.card ι
    have hn : (1 : ℝ) < n := by exact_mod_cast Fintype.one_lt_card
    set T : ℝ → ℝ := fun x => ∑ j, (σ j : ℝ → ℝ) x
    have hST : ∀ i x, S i x = T x - (σ i : ℝ → ℝ) x := fun i x => by
      simp only [S, T]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      ring
    have hsumS : ∀ x, ∑ i, S i x = (n - 1) * T x := fun x => by
      simp only [hST, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    set C : ι → ℝ := fun i => ∫ y in (0 : ℝ)..1, S i y
    have hTae : ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), T x = (∑ i, C i) / (n - 1) := by
      filter_upwards [ae_all_iff.2 hSconst] with x hx
      rw [eq_div_iff (by linarith), mul_comm, ← hsumS]
      exact Finset.sum_congr rfl fun i _ => hx i
    intro i
    set c := (∑ k, C k) / (n - 1) - C i
    have hae : ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), (σ i : ℝ → ℝ) x = c := by
      filter_upwards [hTae, hSconst i] with x hT hS
      have := hST i x
      simp only [c, C]
      linarith
    refine ⟨c, ?_, hae⟩
    have hint : ∫ x in (0 : ℝ)..1, (σ i : ℝ → ℝ) x = c := by
      rw [intervalIntegral_congr_of_ae hae ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩]
      simp
    rw [← hint]
    exact (hP1 _ (σ i).2).2.2.1
  · intro hc
    choose c hc0 hcae using hc
    rw [MathlibExt.GameTheory.StrategicGame.isNash_iff_update_le]
    intro i t
    have hSae : ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)),
        S i x = ∑ j ∈ Finset.univ.erase i, c j := by
      filter_upwards [ae_all_iff.2 hcae] with x hx
      exact Finset.sum_congr rfl fun j _ => hx j
    rw [teamGame_payoff_update]
    change payoff t (S i) ≤ payoff (σ i) (S i)
    rw [payoff_congr_right hSae, payoff_congr_right hSae, payoff_const_right, payoff_const_right,
      mcaExcess_congr (hcae i), mcaExcess_const, mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg zero_le_two (Finset.sum_nonneg fun j _ => (hc0 j).le))
      (hP1 _ t.2).2.2.2

-- **Nash equilibria of the continuous team game.** In the continuous game of at least two teams,
-- a profile is a Nash equilibrium exactly when every team plays a positive constant function on
-- `[0, 1]`; the constants need not be equal.
theorem isNash_continuous_iff [Nontrivial ι] (σ : ι → {f : ℝ → ℝ // IsContinuousStrategy f}) :
    (teamGame IsContinuousStrategy (isContinuousStrategy_const one_pos) ι).IsNash σ ↔
      ∀ i, ∃ c > 0, ∀ x ∈ Icc (0 : ℝ) 1, (σ i : ℝ → ℝ) x = c := by
  rw [isNash_iff_ae_const isStrategyClass_continuous]
  refine forall_congr' fun i => exists_congr fun c => and_congr_right fun _ => ⟨fun h => ?_,
    fun h => ?_⟩
  · exact Measure.eqOn_Icc_of_ae_eq volume zero_ne_one h (σ i).2.1 continuousOn_const
  · rw [ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall h

-- **Nash equilibria of the bounded measurable team game.** In the bounded measurable game of at
-- least two teams, a profile is a Nash equilibrium exactly when every team plays a function equal
-- almost everywhere on `[0, 1]` to a positive constant; the constants need not be equal.
theorem isNash_bounded_iff [Nontrivial ι] (σ : ι → {f : ℝ → ℝ // IsBoundedStrategy f}) :
    (teamGame IsBoundedStrategy (isBoundedStrategy_const one_pos) ι).IsNash σ ↔
      ∀ i, ∃ c > 0, ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), (σ i : ℝ → ℝ) x = c :=
  isNash_iff_ae_const isStrategyClass_bounded _ σ

end Domains.Biology.Ecology.TeamGame

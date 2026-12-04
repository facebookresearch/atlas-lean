/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.PopulationContest
public import MathlibExt.MeasureTheory.Integral.IntervalIntegral.AffinePrimitive
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.UnitInterval
public import Mathlib.Tactic.LinearCombination

/-!
# The continuous competitive-ability game

In the continuous model of Menden-Deuer, Rowlett, Nursultanov, Collins and Rynearson, the
competitive abilities of the individuals of a species range over `[0, 1]`, and a species'
strategy is a continuous map `f : [0, 1] → [0, ∞)` with abundance `F(1) = ∫₀¹ f > 0` and mean
competitive ability `MCA(f) = (∫₀¹ x f(x) dx) / F(1) ≤ 1 / 2` (Definition 2). The payoff of
species `k` against the profile `f` is Eq (4),

`℘(f_k; f_{-k}) = (∑ ℓ, F_ℓ(1))⁻¹ * ∫₀¹ f_k(x) (∫₀ˣ ∑ ℓ, f_ℓ - ∫ₓ¹ ∑ ℓ, f_ℓ) dx`.

A map on `[0, 1]` is integrated through `extend`, its extension to `ℝ` that is constant
outside `[0, 1]`; the integrals over subintervals of `[0, 1]` only see its values on `[0, 1]`.

The game is a `MathlibExt.GameTheory.PopulationContest`, so its Nash equilibria and its
equilibrium strategies (Definition 3) are described by the unbeatable strategies, which are
the positive constants.

## Main definitions

* `extend f`: the extension of a continuous map on `[0, 1]` to `ℝ`, constant outside `[0, 1]`.
* `abundance f` and `mca f`: the abundance `F(1)` and the mean competitive ability `MCA(f)`.
* `IsStrategy f`: `f` is a strategy (Definition 2); `strategies` is the set of strategies.
* `payoff f k`: the payoff Eq (4) of species `k` at the profile `f`.
* `game n`: the game of `n` species as a `StrategicGame`, so that `StrategicGame.IsNash` is the
  source's equilibrium point (Definition 3).
* `IsEquilibriumStrategy n f`: `f` is the strategy of some species in some equilibrium point of
  `game n` (Definition 3).

The characterizations of the equilibrium strategies and equilibrium points are stated in
`Domains.Biology.Dynamics.CompetitiveAbility.EquilibriumStrategies`.

## References

* S. Menden-Deuer, J. Rowlett, M. Nursultanov, S. Collins and T. Rynearson, "Biodiversity of
  marine microbes is safeguarded by phenotypic heterogeneity in ecological traits", PLoS ONE
  16(8) (2021) e0254799, Definitions 2 and 3, Eqs (2) and (4), Theorem 1 and its proof in the
  S2 Appendix, <https://doi.org/10.1371/journal.pone.0254799>.
-/

@[expose] public section

namespace Domains.Biology.Dynamics.CompetitiveAbility.Continuous

open Set MeasureTheory intervalIntegral MathlibExt.GameTheory

/-- **Extension of a strategy of the continuous competition game.** The extension of a
continuous map `f` on `[0, 1]` to `ℝ` that equals `f 0` below `0` and `f 1` above `1`.

Source: Menden-Deuer, Rowlett, Nursultanov, Collins and Rynearson, PLoS ONE 16(8) (2021)
e0254799, Definition 2 (integrals of a strategy over `[0, 1]`); the extension outside `[0, 1]`
is a convention of this formalization. -/
noncomputable def extend (f : C(unitInterval, ℝ)) : ℝ → ℝ := IccExtend zero_le_one f

/-- **Abundance in the continuous competition game.** The abundance `F(1) = ∫₀¹ f(x) dx` of a
continuous map `f` on `[0, 1]`.

Source: Menden-Deuer, Rowlett, Nursultanov, Collins and Rynearson, PLoS ONE 16(8) (2021)
e0254799, Definition 2, Eq (2). -/
noncomputable def abundance (f : C(unitInterval, ℝ)) : ℝ := ∫ x in (0 : ℝ)..1, extend f x

/-- **Mean competitive ability in the continuous competition game.** The mean competitive
ability `MCA(f) = (∫₀¹ x f(x) dx) / F(1)` of a continuous map `f` on `[0, 1]` (with
`x / 0 = 0`).

Source: Menden-Deuer, Rowlett, Nursultanov, Collins and Rynearson, PLoS ONE 16(8) (2021)
e0254799, Definition 2, Eq (2). -/
noncomputable def mca (f : C(unitInterval, ℝ)) : ℝ :=
  (∫ x in (0 : ℝ)..1, x * extend f x) / abundance f

/-- **Strategy in the continuous competition game.** A continuous map `f : [0, 1] → ℝ` is a
strategy when `f x ≥ 0` for every `x`, its abundance `∫₀¹ f` is positive, and its mean
competitive ability is at most `1 / 2`.

Source: Menden-Deuer, Rowlett, Nursultanov, Collins and Rynearson, PLoS ONE 16(8) (2021)
e0254799, Definition 2, Eq (2). -/
def IsStrategy (f : C(unitInterval, ℝ)) : Prop :=
  (∀ x, 0 ≤ f x) ∧ 0 < abundance f ∧ mca f ≤ 1 / 2

-- The set of strategies.
def strategies : Set C(unitInterval, ℝ) := {f | IsStrategy f}

/-- **Payoff in the continuous competition game.** The payoff of species `k` at the profile
`f` of continuous maps on `[0, 1]`:
`(∑ ℓ, F_ℓ(1))⁻¹ * ∫₀¹ f_k(x) (∫₀ˣ ∑ ℓ, f_ℓ(t) dt - ∫ₓ¹ ∑ ℓ, f_ℓ(t) dt) dx` (with
`x⁻¹ = 0` for `x = 0`).

Source: Menden-Deuer, Rowlett, Nursultanov, Collins and Rynearson, PLoS ONE 16(8) (2021)
e0254799, Eq (4). -/
noncomputable def payoff {n : ℕ} (f : Fin n → C(unitInterval, ℝ)) (k : Fin n) : ℝ :=
  (∑ ℓ, abundance (f ℓ))⁻¹ *
    ∫ x in (0 : ℝ)..1, extend (f k) x *
      ((∫ t in (0 : ℝ)..x, ∑ ℓ, extend (f ℓ) t) - ∫ t in x..1, ∑ ℓ, extend (f ℓ) t)

/-! ### The extension -/

lemma extend_apply (f : C(unitInterval, ℝ)) (x : ℝ) :
    extend f x = f (projIcc 0 1 zero_le_one x) := rfl

lemma extend_of_mem (f : C(unitInterval, ℝ)) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    extend f x = f ⟨x, hx⟩ := IccExtend_of_mem _ _ hx

lemma continuous_extend (f : C(unitInterval, ℝ)) : Continuous (extend f) :=
  continuous_IccExtend_iff.mpr f.continuous

lemma intervalIntegrable_extend (f : C(unitInterval, ℝ)) (a b : ℝ) :
    IntervalIntegrable (extend f) volume a b :=
  (continuous_extend f).intervalIntegrable a b

lemma extend_add (f g : C(unitInterval, ℝ)) : extend (f + g) = extend f + extend g := rfl

lemma extend_smul (c : ℝ) (f : C(unitInterval, ℝ)) : extend (c • f) = c • extend f := rfl

lemma extend_sum {ι : Type*} (s : Finset ι) (f : ι → C(unitInterval, ℝ)) (x : ℝ) :
    extend (∑ i ∈ s, f i) x = ∑ i ∈ s, extend (f i) x := by
  simp [extend_apply]

lemma extend_const (c : ℝ) : extend (ContinuousMap.const unitInterval c) = fun _ ↦ c := rfl

lemma extend_one : extend (1 : C(unitInterval, ℝ)) = fun _ ↦ 1 := rfl

/-! ### Linear structure -/

-- The primitive `x ↦ ∫₀ˣ g`.
noncomputable def prim (g : C(unitInterval, ℝ)) (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, extend g t

-- The net number of encounters that `f` wins against `g`.
noncomputable def adv (f g : C(unitInterval, ℝ)) : ℝ :=
  ∫ x in (0 : ℝ)..1, extend f x * ((∫ t in (0 : ℝ)..x, extend g t) - ∫ t in x..1, extend g t)

-- The integral of `f` against `2 x - 1`.
noncomputable def tilt (f : C(unitInterval, ℝ)) : ℝ :=
  ∫ x in (0 : ℝ)..1, extend f x * (2 * x - 1)

lemma continuous_prim (g : C(unitInterval, ℝ)) : Continuous (prim g) :=
  continuous_primitive (intervalIntegrable_extend g) 0

lemma prim_add (f g : C(unitInterval, ℝ)) (x : ℝ) : prim (f + g) x = prim f x + prim g x :=
  intervalIntegral.integral_add (intervalIntegrable_extend f 0 x) (intervalIntegrable_extend g 0 x)

lemma prim_smul (c : ℝ) (f : C(unitInterval, ℝ)) (x : ℝ) : prim (c • f) x = c * prim f x :=
  intervalIntegral.integral_const_mul c _

lemma adv_eq (f g : C(unitInterval, ℝ)) :
    adv f g = ∫ x in (0 : ℝ)..1, extend f x * (2 * prim g x - prim g 1) := by
  unfold adv
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  have h := integral_interval_sub_left (intervalIntegrable_extend g 0 1)
    (intervalIntegrable_extend g 0 x)
  simp only [prim]
  rw [← h]
  ring

lemma continuous_adv_integrand (f g : C(unitInterval, ℝ)) :
    Continuous fun x ↦ extend f x * (2 * prim g x - prim g 1) :=
  (continuous_extend f).mul ((continuous_const.mul (continuous_prim g)).sub continuous_const)

lemma abundance_add (f g : C(unitInterval, ℝ)) : abundance (f + g) = abundance f + abundance g :=
  intervalIntegral.integral_add (intervalIntegrable_extend f 0 1) (intervalIntegrable_extend g 0 1)

lemma abundance_smul (c : ℝ) (f : C(unitInterval, ℝ)) : abundance (c • f) = c * abundance f :=
  intervalIntegral.integral_const_mul c _

lemma tilt_add (f g : C(unitInterval, ℝ)) : tilt (f + g) = tilt f + tilt g := by
  unfold tilt
  rw [← intervalIntegral.integral_add]
  · exact intervalIntegral.integral_congr fun x _ ↦ by simp [extend_add, add_mul]
  · exact ((continuous_extend f).mul (by fun_prop)).intervalIntegrable 0 1
  · exact ((continuous_extend g).mul (by fun_prop)).intervalIntegrable 0 1

lemma tilt_smul (c : ℝ) (f : C(unitInterval, ℝ)) : tilt (c • f) = c * tilt f := by
  unfold tilt
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun x _ ↦ by simp [extend_smul, mul_assoc]

-- The abundance as a linear map.
noncomputable def abundanceₗ : C(unitInterval, ℝ) →ₗ[ℝ] ℝ where
  toFun := abundance
  map_add' := abundance_add
  map_smul' := abundance_smul

-- The tilt as a linear map.
noncomputable def tiltₗ : C(unitInterval, ℝ) →ₗ[ℝ] ℝ where
  toFun := tilt
  map_add' := tilt_add
  map_smul' := tilt_smul

-- The advantage as a bilinear map.
noncomputable def advₗ : C(unitInterval, ℝ) →ₗ[ℝ] C(unitInterval, ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ adv
    (fun f g h ↦ by
      simp only [adv_eq]
      rw [← intervalIntegral.integral_add ((continuous_adv_integrand f h).intervalIntegrable 0 1)
        ((continuous_adv_integrand g h).intervalIntegrable 0 1)]
      exact intervalIntegral.integral_congr fun x _ ↦ by simp only [extend_add, Pi.add_apply]; ring)
    (fun c f g ↦ by
      simp only [adv_eq, smul_eq_mul]
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ ↦ by
        simp only [extend_smul, Pi.smul_apply, smul_eq_mul]; ring)
    (fun f g h ↦ by
      simp only [adv_eq]
      rw [← intervalIntegral.integral_add ((continuous_adv_integrand f g).intervalIntegrable 0 1)
        ((continuous_adv_integrand f h).intervalIntegrable 0 1)]
      exact intervalIntegral.integral_congr fun x _ ↦ by simp only [prim_add]; ring)
    (fun c f g ↦ by
      simp only [adv_eq, smul_eq_mul]
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ ↦ by simp only [prim_smul]; ring)

lemma advₗ_apply (f g : C(unitInterval, ℝ)) : advₗ f g = adv f g := rfl

lemma abundanceₗ_apply (f : C(unitInterval, ℝ)) : abundanceₗ f = abundance f := rfl

lemma tiltₗ_apply (f : C(unitInterval, ℝ)) : tiltₗ f = tilt f := rfl

lemma hasDerivAt_prim (g : C(unitInterval, ℝ)) (x : ℝ) : HasDerivAt (prim g) (extend g x) x :=
  ((continuous_extend g).integral_hasStrictDerivAt 0 x).hasDerivAt

-- Competition within a population cancels.
lemma adv_self (f : C(unitInterval, ℝ)) : adv f f = 0 := by
  rw [adv_eq]
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun y ↦ prim f y ^ 2 - prim f 1 * prim f y)
      (extend f x * (2 * prim f x - prim f 1)) x := by
    intro x _
    have h := hasDerivAt_prim f x
    convert (h.pow 2).sub (h.const_mul (prim f 1)) using 1
    ring
  rw [integral_eq_sub_of_hasDerivAt hderiv ((continuous_adv_integrand f f).intervalIntegrable 0 1)]
  simp only [prim, integral_same]
  ring

lemma advₗ_self (f : C(unitInterval, ℝ)) : advₗ f f = 0 := adv_self f

lemma adv_swap (f g : C(unitInterval, ℝ)) : adv f g = -adv g f :=
  PopulationContest.adv_swap (adv := advₗ) advₗ_self f g

/-! ### Constant maps -/

lemma prim_const (c x : ℝ) : prim (ContinuousMap.const unitInterval c) x = x * c := by
  simp [prim, extend_const]

lemma integral_two_mul_sub_one : ∫ x in (0 : ℝ)..1, (2 * x - 1) = 0 := by
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul, integral_id]
  · simp
  · exact (continuous_const.mul continuous_id).intervalIntegrable 0 1
  · exact continuous_const.intervalIntegrable 0 1

-- The advantage over a constant map is proportional to the tilt.
lemma adv_const (f : C(unitInterval, ℝ)) (c : ℝ) :
    adv f (ContinuousMap.const unitInterval c) = c * tilt f := by
  rw [adv_eq, tilt, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun x _ ↦ by simp only [prim_const]; ring

lemma tilt_const (c : ℝ) : tilt (ContinuousMap.const unitInterval c) = 0 := by
  unfold tilt
  simp only [extend_const]
  rw [intervalIntegral.integral_const_mul, integral_two_mul_sub_one, mul_zero]

lemma abundance_const (c : ℝ) : abundance (ContinuousMap.const unitInterval c) = c := by
  simp [abundance, extend_const]

/-! ### Strategies through the tilt -/

lemma tilt_eq (f : C(unitInterval, ℝ)) :
    tilt f = 2 * (∫ x in (0 : ℝ)..1, x * extend f x) - abundance f := by
  unfold tilt abundance
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
  · exact intervalIntegral.integral_congr fun x _ ↦ by ring
  · exact (continuous_const.mul (continuous_id.mul (continuous_extend f))).intervalIntegrable 0 1
  · exact intervalIntegrable_extend f 0 1

-- The mean competitive ability is at most `1 / 2` exactly when the tilt is nonpositive.
lemma mca_le_half_iff {f : C(unitInterval, ℝ)} (hf : 0 < abundance f) :
    mca f ≤ 1 / 2 ↔ tilt f ≤ 0 := by
  rw [mca, div_le_iff₀ hf, tilt_eq]
  constructor <;> intro h <;> linarith

lemma isStrategy_iff {f : C(unitInterval, ℝ)} :
    IsStrategy f ↔ (∀ x, 0 ≤ f x) ∧ 0 < abundance f ∧ tilt f ≤ 0 := by
  constructor
  · rintro ⟨h0, h1, h2⟩
    exact ⟨h0, h1, (mca_le_half_iff h1).mp h2⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨h0, h1, (mca_le_half_iff h1).mpr h2⟩

lemma isStrategy_const {c : ℝ} (hc : 0 < c) : IsStrategy (ContinuousMap.const unitInterval c) :=
  isStrategy_iff.mpr ⟨fun _ ↦ hc.le, by rwa [abundance_const], (tilt_const c).le⟩

lemma isStrategy_one : IsStrategy (1 : C(unitInterval, ℝ)) := isStrategy_const one_pos

instance : Nonempty strategies := ⟨⟨1, isStrategy_one⟩⟩

lemma isStrategy_add {f g : C(unitInterval, ℝ)} (hf : IsStrategy f) (hg : IsStrategy g) :
    IsStrategy (f + g) := by
  rw [isStrategy_iff] at hf hg ⊢
  refine ⟨fun x ↦ add_nonneg (hf.1 x) (hg.1 x), ?_, ?_⟩
  · rw [abundance_add]; exact add_pos hf.2.1 hg.2.1
  · rw [tilt_add]; exact add_nonpos hf.2.2 hg.2.2

-- A continuous map with positive values has positive abundance.
lemma abundance_pos_of_pos {f : C(unitInterval, ℝ)} (hf : ∀ x, 0 < f x) : 0 < abundance f := by
  refine intervalIntegral.integral_pos zero_lt_one (continuous_extend f).continuousOn
    (fun x hx ↦ (hf _).le.trans_eq (extend_apply f x).symm) ⟨0, ?_, ?_⟩
  · exact ⟨le_rfl, zero_le_one⟩
  · rw [extend_apply]; exact hf _

/-! ### The game -/

/-- **Continuous competition game.** The game of `n` species whose strategies are the
strategies of the continuous model and whose payoffs are `payoff` (Eq (4)), as a
`StrategicGame`; `StrategicGame.IsNash` is then the source's equilibrium point.

Source: Menden-Deuer, Rowlett, Nursultanov, Collins and Rynearson, PLoS ONE 16(8) (2021)
e0254799, Definitions 2 and 3 and Eq (4). -/
noncomputable def game (n : ℕ) : StrategicGame (Fin n) fun _ ↦ strategies where
  payoff k σ := payoff (fun ℓ ↦ (σ ℓ : C(unitInterval, ℝ))) k
  strategy_nonempty _ := inferInstance

/-- **Equilibrium strategy of the continuous competition game.** A continuous map `f` on
`[0, 1]` is an equilibrium strategy of the game of `n` species when it is the strategy of some
species in some equilibrium point (Nash equilibrium) of `game n`.

Source: Menden-Deuer, Rowlett, Nursultanov, Collins and Rynearson, PLoS ONE 16(8) (2021)
e0254799, Definition 3. -/
def IsEquilibriumStrategy (n : ℕ) (f : C(unitInterval, ℝ)) : Prop :=
  ∃ σ : Fin n → strategies, (game n).IsNash σ ∧ ∃ k, (σ k : C(unitInterval, ℝ)) = f

lemma payoff_eq {n : ℕ} (f : Fin n → C(unitInterval, ℝ)) (k : Fin n) :
    payoff f k = PopulationContest.payoff abundanceₗ advₗ f k := by
  rw [PopulationContest.payoff, div_eq_inv_mul, map_sum, advₗ_apply, payoff]
  simp only [abundanceₗ_apply, adv, extend_sum]

lemma game_eq (n : ℕ) : game n = PopulationContest.game strategies abundanceₗ advₗ n := by
  simp only [game, PopulationContest.game, StrategicGame.mk.injEq]
  funext k σ
  exact payoff_eq _ k

lemma isEquilibriumStrategy_iff_contest (n : ℕ) (f : C(unitInterval, ℝ)) :
    IsEquilibriumStrategy n f ↔
      PopulationContest.IsEquilibriumStrategy strategies abundanceₗ advₗ n f := by
  simp only [IsEquilibriumStrategy, PopulationContest.IsEquilibriumStrategy, game_eq]

lemma strategies_add_mem : ∀ x ∈ strategies, ∀ y ∈ strategies, x + y ∈ strategies :=
  fun _ hx _ hy ↦ isStrategy_add hx hy

lemma abundanceₗ_pos : ∀ x ∈ strategies, 0 < abundanceₗ x := fun _ hx ↦ hx.2.1

/-! ### Unbeatable strategies -/

-- The constant maps.
def constants : Submodule ℝ C(unitInterval, ℝ) where
  carrier := {f | ∀ x y, f x = f y}
  add_mem' hf hg x y := by simp [hf x y, hg x y]
  zero_mem' _ _ := rfl
  smul_mem' c f hf x y := by simp [hf x y]

lemma eq_const_of_mem_constants {f : C(unitInterval, ℝ)} (hf : f ∈ constants) :
    f = ContinuousMap.const unitInterval (f 0) := by
  ext x; exact hf x 0

-- The restriction to `[0, 1]` of a continuous function on `ℝ`.
def restrict01 (φ : ℝ → ℝ) (hφ : Continuous φ) : C(unitInterval, ℝ) :=
  ContinuousMap.restrict unitInterval ⟨φ, hφ⟩

lemma extend_restrict01 {φ : ℝ → ℝ} (hφ : Continuous φ) {x : ℝ} (hx : x ∈ uIcc (0 : ℝ) 1) :
    extend (restrict01 φ hφ) x = φ x := by
  rw [uIcc_of_le zero_le_one] at hx
  rw [extend_of_mem _ hx]
  rfl

-- Against an unbeatable strategy, every map of zero tilt has zero advantage.
lemma adv_eq_zero_of_isUnbeatable {O : C(unitInterval, ℝ)}
    (hU : PopulationContest.IsUnbeatable strategies advₗ O) (h1 : adv 1 O = 0)
    {h : C(unitInterval, ℝ)} (hh : tilt h = 0) : adv h O = 0 := by
  set ε : ℝ := 1 / (2 * (‖h‖ + 1)) with hε
  have hεpos : 0 < ε := by positivity
  have hεh : ε * ‖h‖ ≤ 1 / 2 := by
    rw [hε, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith [norm_nonneg h]
  have htest : ∀ s : ℝ, |s| = ε → IsStrategy (1 + s • h) := by
    intro s hs
    have hpos : ∀ x, 0 < (1 + s • h) x := by
      intro x
      have hx : |s * h x| ≤ 1 / 2 := by
        rw [abs_mul, hs]
        calc ε * |h x| ≤ ε * ‖h‖ := by
              gcongr; exact (Real.norm_eq_abs _).symm.trans_le (h.norm_coe_le_norm x)
          _ ≤ 1 / 2 := hεh
      have := neg_abs_le (s * h x)
      simp only [ContinuousMap.add_apply, ContinuousMap.one_apply, ContinuousMap.coe_smul,
        Pi.smul_apply, smul_eq_mul]
      linarith
    refine isStrategy_iff.mpr ⟨fun x ↦ (hpos x).le, abundance_pos_of_pos hpos, ?_⟩
    rw [tilt_add, tilt_smul, hh, show (1 : C(unitInterval, ℝ)) =
      ContinuousMap.const unitInterval 1 from rfl, tilt_const]
    simp
  have hp := hU _ (htest ε (abs_of_pos hεpos))
  have hm := hU _ (htest (-ε) (by rw [abs_neg, abs_of_pos hεpos]))
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, advₗ_apply, h1,
    smul_eq_mul, zero_add] at hp hm
  have h1' : adv h O ≤ 0 := nonpos_of_mul_nonpos_right hp hεpos
  have h2' : 0 ≤ adv h O := by nlinarith
  linarith

-- An unbeatable strategy is constant.
lemma mem_constants_of_isUnbeatable {O : C(unitInterval, ℝ)} (hO : IsStrategy O)
    (hU : PopulationContest.IsUnbeatable strategies advₗ O) : O ∈ constants := by
  -- the tilt vanishes: test against the constant strategy `1`
  have h1 : adv 1 O = -tilt O := by
    rw [adv_swap, show (1 : C(unitInterval, ℝ)) = ContinuousMap.const unitInterval 1 from rfl,
      adv_const, one_mul]
  have htilt : tilt O = 0 := by
    have := hU 1 isStrategy_one
    rw [advₗ_apply, h1] at this
    linarith [(isStrategy_iff.mp hO).2.2]
  rw [htilt, neg_zero] at h1
  -- `G x = 2 ∫₀ˣ O - ∫₀¹ O` is a multiple of `2 x - 1` on `[0, 1]`
  set G : ℝ → ℝ := fun x ↦ 2 * prim O x - prim O 1 with hG
  have hGc : Continuous G := (continuous_const.mul (continuous_prim O)).sub continuous_const
  set K : ℝ := ∫ x in (0 : ℝ)..1, (2 * x - 1) ^ 2 with hK
  have hKpos : 0 < K := by
    refine intervalIntegral.integral_pos zero_lt_one (by fun_prop) (fun x _ ↦ sq_nonneg _)
      ⟨0, ?_, by norm_num⟩
    exact ⟨le_rfl, zero_le_one⟩
  set lam : ℝ := (∫ x in (0 : ℝ)..1, G x * (2 * x - 1)) / K with hlam
  set φ : ℝ → ℝ := fun x ↦ G x - lam * (2 * x - 1) with hφ
  have hφc : Continuous φ := hGc.sub (by fun_prop)
  set h := restrict01 φ hφc
  have hext : EqOn (extend h) φ (uIcc 0 1) := fun x hx ↦ extend_restrict01 hφc hx
  have hint1 : IntervalIntegrable (fun x ↦ G x * (2 * x - 1)) volume 0 1 :=
    (hGc.mul (by fun_prop)).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun x ↦ lam * (2 * x - 1) * (2 * x - 1)) volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ ↦ lam * (2 * x - 1) * (2 * x - 1)).intervalIntegrable 0 1
  have htilt_h : tilt h = 0 := by
    unfold tilt
    rw [intervalIntegral.integral_congr fun x hx ↦ by rw [hext hx]]
    simp only [hφ, sub_mul]
    rw [intervalIntegral.integral_sub hint1 hint2]
    have : ∫ x in (0 : ℝ)..1, lam * (2 * x - 1) * (2 * x - 1) = lam * K := by
      rw [hK, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ ↦ by ring
    rw [this, hlam, div_mul_cancel₀ _ hKpos.ne', sub_self]
  have hadv_h := adv_eq_zero_of_isUnbeatable hU h1 htilt_h
  rw [adv_eq, intervalIntegral.integral_congr fun x hx ↦ by rw [hext hx]] at hadv_h
  -- so `∫₀¹ φ² = 0`
  have hsq : ∫ x in (0 : ℝ)..1, φ x ^ 2 = 0 := by
    have hsplit : ∀ x, φ x ^ 2 = φ x * (2 * prim O x - prim O 1) - lam * (φ x * (2 * x - 1)) :=
      fun x ↦ by simp only [hφ, hG]; ring
    rw [intervalIntegral.integral_congr fun x _ ↦ hsplit x, intervalIntegral.integral_sub,
      hadv_h, intervalIntegral.integral_const_mul]
    · have : ∫ x in (0 : ℝ)..1, φ x * (2 * x - 1) = tilt h := by
        rw [tilt]
        refine intervalIntegral.integral_congr (f := fun x ↦ φ x * (2 * x - 1))
          (g := fun x ↦ extend h x * (2 * x - 1)) fun x hx ↦ ?_
        dsimp only
        rw [hext hx]
      rw [this, htilt_h, mul_zero, sub_zero]
    · exact (hφc.mul hGc).intervalIntegrable 0 1
    · exact (continuous_const.mul (hφc.mul (by fun_prop))).intervalIntegrable 0 1
  have hφ0 : ∀ x ∈ Icc (0 : ℝ) 1, φ x = 0 := by
    intro x hx
    by_contra hne
    have := intervalIntegral.integral_pos zero_lt_one (hφc.pow 2).continuousOn
      (fun y _ ↦ sq_nonneg (φ y))
      ⟨x, hx, lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne))⟩
    simp only [Pi.pow_apply] at this
    linarith
  -- hence `∫₀ˣ O` is affine on `[0, 1]`, and `O` is constant
  have haff : ∀ x ∈ Icc (0 : ℝ) 1,
      ∫ t in (0 : ℝ)..x, extend O t = (prim O 1 - lam) / 2 + lam * x := by
    intro x hx
    have := hφ0 x hx
    simp only [hφ, hG] at this
    change prim O x = _
    linarith
  have hconst := MathlibExt.eqOn_Icc_of_integral_eq_affine (continuous_extend O) zero_lt_one haff
  intro x y
  rw [← extend_of_mem O x.2, ← extend_of_mem O y.2, hconst x x.2, hconst y y.2]

-- A constant strategy is unbeatable.
lemma isUnbeatable_of_mem_constants {O : C(unitInterval, ℝ)} (hO : IsStrategy O)
    (hW : O ∈ constants) : PopulationContest.IsUnbeatable strategies advₗ O := by
  intro f hf
  rw [advₗ_apply, eq_const_of_mem_constants hW, adv_const]
  exact mul_nonpos_of_nonneg_of_nonpos (hO.1 0) (isStrategy_iff.mp hf).2.2

-- The unbeatable strategies are exactly the constant ones.
lemma isUnbeatable_iff :
    ∀ O ∈ strategies, PopulationContest.IsUnbeatable strategies advₗ O ↔ O ∈ constants :=
  fun _ hO ↦ ⟨mem_constants_of_isUnbeatable hO, isUnbeatable_of_mem_constants hO⟩

-- The equilibrium strategies are exactly the constant strategies.
lemma isEquilibriumStrategy_iff_constants {n : ℕ} (hn : 2 ≤ n) (f : C(unitInterval, ℝ)) :
    IsEquilibriumStrategy n f ↔ IsStrategy f ∧ f ∈ constants := by
  rw [isEquilibriumStrategy_iff_contest]
  exact PopulationContest.isEquilibriumStrategy_iff strategies_add_mem abundanceₗ_pos
    advₗ_self constants isUnbeatable_iff hn f

-- A profile is an equilibrium point exactly when all its strategies are constant.
lemma isNash_iff_constants {n : ℕ} (hn : 2 ≤ n) (σ : Fin n → strategies) :
    (game n).IsNash σ ↔ ∀ k, (σ k : C(unitInterval, ℝ)) ∈ constants := by
  rw [game_eq]
  exact PopulationContest.isNash_iff_forall_mem strategies_add_mem abundanceₗ_pos advₗ_self
    constants isUnbeatable_iff hn σ

-- The constant strategies are the positive constants.
lemma isStrategy_and_mem_constants_iff (f : C(unitInterval, ℝ)) :
    IsStrategy f ∧ f ∈ constants ↔ ∃ c, 0 < c ∧ ∀ x, f x = c := by
  constructor
  · rintro ⟨hf, hW⟩
    refine ⟨f 0, ?_, fun x ↦ hW x 0⟩
    have := hf.2.1
    rwa [eq_const_of_mem_constants hW, abundance_const] at this
  · rintro ⟨c, hc, hf⟩
    have : f = ContinuousMap.const unitInterval c := by ext x; exact hf x
    subst this
    exact ⟨isStrategy_const hc, fun _ _ ↦ rfl⟩

end Domains.Biology.Dynamics.CompetitiveAbility.Continuous

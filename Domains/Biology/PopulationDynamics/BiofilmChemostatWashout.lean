/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import MathlibExt.Analysis.ODE.FiniteClock
import MathlibExt.Analysis.ODE.PolyhedralInvariant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Boundary dynamics of the variable-dilution chemostat

Coordinates `0, 1, 2` denote nutrient, suspended biomass and wall biomass respectively.
The physical field is used strictly below capacity; the rescaled field extends to capacity.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace BiofilmChemostat

/-- For capacity `c`, attachment and detachment rates `α, β`, and growth functions `f, g`,
the dimensionless physical-time field at `(S,u,w)` has components
`D(1-S)-f(S)u-g(S)w`, `(f(S)-D)u-αu+βw`, and `(g(S)-β)w+αu`, where `D=c/(c-w)`.
All parameters and coordinates are real. Division is totalized; only `w < c`, `0 < c`
represents the original reactor.

Sources: X. Duan and S. S. Pilyugin, *A Chemostat Model with Variable Dilution Rate Due to
Biofilm Growth*, arXiv:2411.05213v1, Eqs. (3) and (5). -/
noncomputable def physicalField (c α β : ℝ) (f g : ℝ → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let D := c / (c - x 2)
  ![D * (1 - x 0) - f (x 0) * x 1 - g (x 0) * x 2,
    (f (x 0) - D) * x 1 - α * x 1 + β * x 2, (g (x 0) - β) * x 2 + α * x 1]

/-- For real `c, α, β`, real functions `f, g`, and state `(S,u,w)`, put `q=1-w/c`.
The rescaled field is `(1-S-q(uf(S)+wg(S)), -u+q((f(S)-α)u+βw), q(αu+(g(S)-β)w))`.
Real division is totalized; in the model `c > 0`, and `w=c` is included.

Sources: X. Duan and S. S. Pilyugin, *A Chemostat Model with Variable Dilution Rate Due to
Biofilm Growth*, arXiv:2411.05213v1, Eq. (7). -/
noncomputable def rescaledField (c α β : ℝ) (f g : ℝ → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let q := 1 - x 2 / c
  ![1 - x 0 - q * (x 1 * f (x 0) + x 2 * g (x 0)),
    -x 1 + q * ((f (x 0) - α) * x 1 + β * x 2), q * (α * x 1 + (g (x 0) - β) * x 2)]

/-- For real capacity `c`, the closed state space consists of triples `(S,u,w)` with
`0 ≤ S ≤ 1`, `0 ≤ u` and `0 ≤ w ≤ c`.

Sources: Duan and Pilyugin, arXiv:2411.05213v1, §2 immediately before Theorem 2.1. -/
def stateSpace (c : ℝ) : Set (Fin 3 → ℝ) :=
  {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 2 ≤ c}

/-- At any triple with wall biomass `w < c` and capacity `c > 0`, for arbitrary real rates
`α, β` and growth functions `f, g`, the rescaled field is `1-w/c` times the physical field.

Sources: Duan and Pilyugin, arXiv:2411.05213v1, Eq. (6) and Remark 3.3. -/
theorem rescaledField_eq_smul {c : ℝ} (hc : 0 < c) (α β : ℝ) (f g : ℝ → ℝ)
    {x : Fin 3 → ℝ} (hw : x 2 < c) :
    rescaledField c α β f g x = (1 - x 2 / c) • physicalField c α β f g x := by
  funext i
  fin_cases i
  · simp [rescaledField, physicalField, Pi.smul_apply, smul_eq_mul]
    field_simp [hc.ne', (sub_pos.mpr hw).ne']; ring
  · simp [rescaledField, physicalField, Pi.smul_apply, smul_eq_mul]
    field_simp [hc.ne', (sub_pos.mpr hw).ne']; ring
  · change (1 - x 2 / c) * (α * x 1 + (g (x 0) - β) * x 2) =
      (1 - x 2 / c) * ((g (x 0) - β) * x 2 + α * x 1)
    rw [add_comm (α * x 1)]

private theorem sum_field (c α β : ℝ) (f g : ℝ → ℝ) (x : Fin 3 → ℝ) :
    rescaledField c α β f g x 0 + rescaledField c α β f g x 1 + rescaledField c α β f g x 2 =
      1 - x 0 - x 1 := by
  simp [rescaledField]
  ring

/-- If `c, α, β > 0`, `f(0)=g(0)=0`, and `(S,u,w)` is in the closed state space on at least
one face (`S=0`, `S=1`, `u=0`, `w=0` or `w=c`), its rescaled field vanishes exactly when it
is washout `(1,0,0)` or the clogged state `(1,0,c)`. No monotonicity of `f, g` is needed.

Sources: Duan and Pilyugin, arXiv:2411.05213v1, §3, Eq. (8) and the paragraph following it. -/
theorem boundary_equilibria {c α β : ℝ} (hc : 0 < c) (hα : 0 < α) (hβ : 0 < β)
    {f g : ℝ → ℝ} (hf : f 0 = 0) (hg : g 0 = 0) {x : Fin 3 → ℝ} (hx : x ∈ stateSpace c)
    (hb : x 0 = 0 ∨ x 0 = 1 ∨ x 1 = 0 ∨ x 2 = 0 ∨ x 2 = c) :
    rescaledField c α β f g x = 0 ↔ x = ![1, 0, 0] ∨ x = ![1, 0, c] := by
  constructor
  · intro he
    have hbalance := sum_field c α β f g x
    rw [he] at hbalance
    have hsu : x 0 + x 1 = 1 := by simpa using (show x 0 + x 1 = 1 by
      change 0 + 0 + 0 = 1 - x 0 - x 1 at hbalance
      linarith)
    have e0 := congrFun he 0
    have e1 := congrFun he 1
    have e2 := congrFun he 2
    have hu : x 1 = 0 := by
      rcases hb with h | h | h | h | h
      · simp [rescaledField, h, hf, hg] at e0
      · linarith
      · exact h
      · simpa [rescaledField, h, hα.ne'] using e2
      · simpa [rescaledField, h, hc.ne'] using e1
    have hs : x 0 = 1 := by linarith
    have hw : x 2 = 0 ∨ x 2 = c := by
      by_contra! h
      have hp : 0 < 1 - x 2 / c := sub_pos.mpr ((div_lt_one hc).2 (lt_of_le_of_ne hx.2.2.2.2 h.2))
      have hz : 0 < (1 - x 2 / c) * (β * x 2) :=
        mul_pos hp (mul_pos hβ (lt_of_le_of_ne hx.2.2.2.1 h.1.symm))
      simp [rescaledField, hu, hz.ne'] at e1
    rcases hw with h | h
    · left; funext i; fin_cases i <;> simp [hs, hu, h]
    · right; funext i; fin_cases i <;> simp [hs, hu, h]
  · rintro (rfl | rfl) <;> funext i <;> fin_cases i <;> simp [rescaledField, hc.ne']

private noncomputable def faces : Fin 6 → (Fin 3 → ℝ) →L[ℝ] ℝ :=
  let π (i : Fin 3) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i
  ![-π 0, π 0, -π 1, -π 2, π 2, π 0 + π 1 + π 2]

private noncomputable def bounds (c M : ℝ) : Fin 6 → ℝ := ![0, 1, 0, 0, c, M]

open MathlibExt.Analysis.ODE

private lemma mem_cut {c M : ℝ} {x : Fin 3 → ℝ} :
    x ∈ polyhedron faces (bounds c M) ↔ x ∈ stateSpace c ∧ x 0 + x 1 + x 2 ≤ M := by
  constructor
  · intro h
    exact ⟨⟨by simpa [faces, bounds] using h 0, h 1, by simpa [faces, bounds] using h 2,
      by simpa [faces, bounds] using h 3, h 4⟩, h 5⟩
  · rintro ⟨⟨h0, h1, h2, h3, h4⟩, h5⟩ i
    fin_cases i <;> simp_all [faces, bounds]

private lemma inward {c α β M : ℝ} (hc : 0 < c) (ha : 0 ≤ α) (hb : 0 ≤ β) (hM : 1 + c ≤ M)
    {f g : ℝ → ℝ} (hf : f 0 = 0) (hg : g 0 = 0) (hf1 : 0 ≤ f 1) (hg1 : 0 ≤ g 1)
    (x : Fin 3 → ℝ) (hx : x ∈ polyhedron faces (bounds c M)) (i : Fin 6)
    (he : faces i x = bounds c M i) : faces i (rescaledField c α β f g x) ≤ 0 := by
  obtain ⟨⟨hs, hs', hu, hw, hw'⟩, _⟩ := mem_cut.mp hx
  have hq : 0 ≤ 1 - x 2 / c := sub_nonneg.mpr ((div_le_one hc).2 hw')
  fin_cases i
  · have hz : x 0 = 0 := by simpa [faces, bounds] using he
    simp [faces, rescaledField, hz, hf, hg]
  · have hz : x 0 = 1 := he
    simpa [faces, rescaledField, hz] using
      mul_nonneg hq (add_nonneg (mul_nonneg hu hf1) (mul_nonneg hw hg1))
  · have hz : x 1 = 0 := by simpa [faces, bounds] using he
    simpa [faces, rescaledField, hz] using mul_nonneg hq (mul_nonneg hb hw)
  · have hz : x 2 = 0 := by simpa [faces, bounds] using he
    simpa [faces, rescaledField, hz] using mul_nonneg ha hu
  · have hz : x 2 = c := he
    simp [faces, rescaledField, hz, hc.ne']
  · change x 0 + x 1 + x 2 = M at he
    change rescaledField c α β f g x 0 + rescaledField c α β f g x 1 +
      rescaledField c α β f g x 2 ≤ 0
    rw [sum_field]; linarith

private lemma field_lipschitz {c α β : ℝ} {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) : LocallyLipschitz (rescaledField c α β f g) := by
  apply ContDiff.locallyLipschitz (𝕂 := ℝ)
  apply contDiff_pi.2
  intro i
  fin_cases i <;> dsimp [rescaledField] <;> fun_prop

/-- Suppose `c > 0`, `α,β ≥ 0` and `f,g : ℝ → ℝ` are continuously differentiable, zero at
zero and nonnegative at one. Every initial triple in `0 ≤ S ≤ 1`, `u ≥ 0`, `0 ≤ w ≤ c`
has a global forward solution of the rescaled field staying in this region; any other forward
solution with the same initial state agrees with it on `[0,∞)`. The auxiliary bound is
`S+u+w ≤ max(1+c,S(0)+u(0)+w(0))` throughout. These hypotheses do not require monotonicity.

Sources: Duan and Pilyugin, arXiv:2411.05213v1, Theorem 2.1. The bound from the total
balance and the weaker growth-function assumptions are derived here. -/
theorem exists_unique_forward {c α β : ℝ} (hc : 0 < c) (ha : 0 ≤ α) (hb : 0 ≤ β)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hf1 : 0 ≤ f 1) (hg1 : 0 ≤ g 1) {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ stateSpace c) :
    ∃ x : ℝ → Fin 3 → ℝ, x 0 = x₀ ∧ (∀ t ≥ 0, x t ∈ stateSpace c ∧
      x t 0 + x t 1 + x t 2 ≤ max (1 + c) (x₀ 0 + x₀ 1 + x₀ 2) ∧
      HasDerivAt x (rescaledField c α β f g (x t)) t) ∧
      ∀ y : ℝ → Fin 3 → ℝ, y 0 = x₀ → (∀ t ≥ 0, HasDerivAt y (rescaledField c α β f g (y t)) t) →
        EqOn y x (Ici 0) := by
  let M := max (1 + c) (x₀ 0 + x₀ 1 + x₀ 2)
  have hinit : x₀ ∈ polyhedron faces (bounds c M) := mem_cut.mpr ⟨hx₀, le_max_right ..⟩
  have hbd := inward hc ha hb (le_max_left (1 + c) (x₀ 0 + x₀ 1 + x₀ 2)) hf0 hg0 hf1 hg1
  have hL := field_lipschitz (c := c) (α := α) (β := β) hf hg
  have hB : Bornology.IsBounded (polyhedron faces (bounds c M)) := by
    apply (isCompact_Icc : IsCompact (Icc (0 : Fin 3 → ℝ) (fun _ ↦ M))).isBounded.subset
    intro z hz
    obtain ⟨⟨h0, _, h1, h2, _⟩, hsum⟩ := mem_cut.mp hz
    constructor <;> intro i <;> fin_cases i <;> simp <;> linarith
  obtain ⟨x, h0, h⟩ := exists_forward_solution_polyhedron hL hB hbd 0 hinit
  refine ⟨x, h0, fun t ht ↦ ⟨(mem_cut.mp (h t ht).1).1, (mem_cut.mp (h t ht).1).2,
    (h t ht).2⟩, fun y hy hyd ↦ ?_⟩
  exact eqOn_Ici_of_polyhedron hL hB hbd hyd (fun t ht ↦ (h t ht).2) (hy ▸ hinit) (hy.trans h0.symm)

/-- Let `c > 0`, `α, β` be real and `g` continuous at one with `β < g(1)`. Suppose a rescaled
forward trajectory in the state space converges to `(1,0,c)` and the physical clock has
speed `1-w/c` for nonnegative rescaled time. Then the clock has a finite real limit. No
exponential rate of convergence of the trajectory is assumed. The function `f` is arbitrary.

Sources: Duan and Pilyugin, arXiv:2411.05213v1, Eq. (6) and Lemma 4.2, in the regime
`ν = g(1)-β > 0` used in its proof. -/
theorem finite_clock_of_clogging {c α β : ℝ} (hc : 0 < c) {f g : ℝ → ℝ}
    (hg : ContinuousAt g 1) (hβ : β < g 1) {x : ℝ → Fin 3 → ℝ} {t : ℝ → ℝ}
    (hx : ∀ s ≥ 0, HasDerivAt x (rescaledField c α β f g (x s)) s)
    (hΩ : ∀ s ≥ 0, x s ∈ stateSpace c) (hlim : Tendsto x atTop (𝓝 ![1, 0, c]))
    (hclock : ∀ s ≥ 0, HasDerivAt t (1 - x s 2 / c) s) : ∃ L : ℝ, Tendsto t atTop (𝓝 L) := by
  let q (s : ℝ) := 1 - x s 2 / c
  let a (s : ℝ) := (α * x s 1 + (g (x s 0) - β) * x s 2) / c
  have hS : Tendsto (fun s ↦ x s 0) atTop (𝓝 1) := tendsto_pi_nhds.mp hlim 0
  have hu : Tendsto (fun s ↦ x s 1) atTop (𝓝 0) := tendsto_pi_nhds.mp hlim 1
  have hw : Tendsto (fun s ↦ x s 2) atTop (𝓝 c) := tendsto_pi_nhds.mp hlim 2
  have hlimA : Tendsto a atTop (𝓝 (g 1 - β)) := by
    simpa [a, hc.ne'] using
      ((hu.const_mul α).add (((hg.tendsto.comp hS).sub_const β).mul hw)).div_const c
  let k := (g 1 - β) / 2
  have hk : 0 < k := by dsimp [k]; linarith
  have hevent : ∀ᶠ s in atTop, k < a s :=
    hlimA (Ioi_mem_nhds (show k < g 1 - β by dsimp [k]; linarith))
  apply exists_clock_limit_of_speed_decay (q := q) (v := fun s ↦ -a s * q s) hk
  filter_upwards [hevent, eventually_ge_atTop (0 : ℝ)] with s hs hs0
  have hq : 0 ≤ q s := sub_nonneg.mpr ((div_le_one hc).2 (hΩ s hs0).2.2.2.2)
  refine ⟨hclock s hs0, ?_, hq, mul_le_mul_of_nonneg_right (neg_le_neg hs.le) hq⟩
  convert (((hasDerivAt_pi.mp (hx s hs0) 2).div_const c).const_sub 1) using 1
  dsimp [q, a, rescaledField]
  ring

end BiofilmChemostat

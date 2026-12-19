/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-! # Strict incentives and payroll under a two-check wage cap -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.StrictEffortPayroll

/-- **Expected pay for two independent performance checks.** The worker selects
an effort $z$ in the unit interval at cost $z²$. Each check succeeds with probability
$z$, independently conditional on effort. Pay nothing for no successes, $u$ for
one success, and $v$ for two successes. A monotone contract requires $0≤u≤v$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, uses unilateral
payoff comparisons. The performance experiment and wages are specified here. -/
def pay (u v z : ℝ) := 2 * z * (1 - z) * u + z ^ 2 * v

/-- **A looser wage ceiling can destroy attainment of the least strict payroll.**
For target effort $0<e<1/2$ and any real ceiling $M$, require that effort be
the unique maximizer of pay net of effort cost. This is feasible exactly when
$M≥e/(1-e)$. Below $M=1$ the least expected wage is attained uniquely by setting
the two-success award to $M$. At $M≥1$ the infimum is $e²$ but no strict contract
attains it, however high the cap. If weak implementation suffices instead, awards
zero and one give exactly that wage and make every effort optimal.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, defines the
unilateral comparison. The distinction between weak and strict implementation is derived here. -/
theorem budget (e M : ℝ) (target : e ∈ Set.Ioo 0 (1 / 2)) :
    let K := e / (1 - e); let B := e * (1 - M) / (1 - 2 * e)
    let net := fun u v z => pay u v z - z ^ 2
    let strict := fun u v : ℝ => 0≤u ∧ u≤v ∧ v≤M ∧
      ∀ z ∈ Set.Icc (0 : ℝ) 1, z≠e → net u v z<net u v e
    ((∃ u v, strict u v) ↔ K≤M) ∧
      (K≤M → M<1 → strict B M ∧ ∀ u v, strict u v →
        pay B M e≤pay u v e ∧ (pay B M e=pay u v e ↔ u=B ∧ v=M)) ∧
      (1≤M → (∀ z : ℝ, net 0 1 z=0) ∧ pay 0 1 e=e ^ 2 ∧
        (∀ u v, strict u v → e ^ 2<pay u v e) ∧ ∀ δ>0,∃ u v, strict u v ∧ pay u v e<e ^ 2 + δ) := by
  intro K B net strict; have ep := target.1; have et := target.2
  have den : 0<1 - 2 * e := by linarith
  have d1 : 0<1 - e := by linarith
  have kpos : 0<K := div_pos ep d1; have km : K * (1 - e)=e := div_mul_cancel₀ _ d1.ne'
  have bm : B * (1 - 2 * e)=e * (1 - M) := div_mul_cancel₀ _ den.ne'
  let V := fun u : ℝ => 1 - (1 - 2 * e) * u / e
  have ve u : e * V u=e - (1 - 2 * e) * u := by dsimp [V]; field_simp
  have rule u v : strict u v ↔ 0<u ∧ u≤K ∧ B≤u ∧ v=V u := by
    constructor
    · rintro ⟨un, uv, vm, win⟩
      have maxOn : IsMaxOn (net u v) (Set.Icc (0 : ℝ) 1) e := by
        intro z hz; by_cases eq : z=e
        · subst z; exact le_rfl
        · exact (win z hz eq).le
      have localMax := maxOn.isLocalMax (Icc_mem_nhds ep (by linarith : e<1))
      have hd : HasDerivAt (net u v) (2 * u + 2 * e * (v - 2 * u - 1)) e := by
        have z := hasDerivAt_id e
        have H := ((z.const_mul (2 * u)).add ((z.pow 2).const_mul (v - 2 * u - 1)))
        convert H using 1
        · funext t; dsimp [net, pay]; ring
        · dsimp; ring
      have F := localMax.hasDerivAt_eq_zero hd
      have eq : v=V u := by apply mul_left_cancel₀ ep.ne'; nlinarith only [F, ve u]
      have up : 0<u := by
        by_contra! no; have zero := le_antisymm no un; subst u
        have v1 : v=1 := by simpa [V] using eq
        have h := win 0 ⟨le_rfl, by norm_num⟩ ep.ne; rw [v1] at h; dsimp [net, pay] at h; linarith
      refine ⟨up, ?_, ?_, eq⟩
      · apply (le_div_iff₀ d1).2; nlinarith only [F, mul_nonneg ep.le (sub_nonneg.mpr uv)]
      · apply (div_le_iff₀ den).2; nlinarith only [F, mul_nonneg ep.le (sub_nonneg.mpr vm)]
    · rintro ⟨up, uk, bu, rfl⟩
      have ord : u≤V u := by
        apply le_of_mul_le_mul_left (a := e) _ ep; nlinarith only [ve u, (le_div_iff₀ d1).1 uk]
      have top : V u≤M := by
        apply le_of_mul_le_mul_left (a := e) _ ep; nlinarith only [ve u, (div_le_iff₀ den).1 bu]
      refine ⟨up.le, ord, top, ?_⟩; intro z _ ne
      have gap : (net u (V u) e - net u (V u) z) * e=u * (z - e) ^ 2 := by
        dsimp [net, pay, V]; field_simp; ring
      have g := mul_pos up (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)); rw [← gap] at g
      exact sub_pos.mp (pos_of_mul_pos_left g ep.le)
  have charge u : pay u (V u) e=e ^ 2 + e * u := by dsimp [pay, V]; field_simp; ring
  have possible : B≤K ↔ K≤M := by
    rw [div_le_iff₀ den]; have h : K * (1 - 2 * e)=e - e * K := by nlinarith only [km]
    rw [h]; constructor <;> intro cmp <;> first
      | apply le_of_mul_le_mul_left (a := e) _ ep; nlinarith only [cmp]
      | nlinarith only [mul_nonneg ep.le (sub_nonneg.mpr cmp)]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨u, v, w⟩; obtain ⟨_, uk, bu, _⟩ := (rule _ _).1 w; exact possible.1 (bu.trans uk)
  · intro bound; exact ⟨K, V K, (rule _ _).2 ⟨kpos, le_rfl, possible.2 bound, rfl⟩⟩
  · intro bound low; have bp : 0<B := div_pos (mul_pos ep (sub_pos.mpr low)) den
    have bind : M=V B := by apply mul_left_cancel₀ ep.ne'; nlinarith only [bm, ve B]
    refine ⟨(rule _ _).2 ⟨bp, possible.2 bound, le_rfl, bind⟩, ?_⟩; intro u v w
    obtain ⟨_, _, bu, rfl⟩ := (rule _ _).1 w; rw [bind, charge, charge]
    refine ⟨by nlinarith only [mul_nonneg ep.le (sub_nonneg.mpr bu)], ?_, ?_⟩
    · intro tie; have eq : u=B := by apply mul_left_cancel₀ ep.ne'; linarith only [tie]
      exact ⟨eq, congrArg V eq⟩
    · rintro ⟨rfl, _⟩; rfl
  · intro large; have bn : B≤0 := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos ep.le (by linarith)) den.le
    refine ⟨fun z => by dsimp [net, pay]; ring, by dsimp [pay]; ring, ?_, ?_⟩
    · intro u v w; obtain ⟨up, _, _, rfl⟩ := (rule _ _).1 w
      rw [charge]; linarith only [mul_pos ep up]
    · intro δ dp; let u := min K (δ / 2 / e)
      have up : 0<u := lt_min kpos (by positivity)
      refine ⟨u, V u, (rule _ _).2 ⟨up, min_le_left .., bn.trans up.le, rfl⟩, ?_⟩; rw [charge]
      have maxU : u≤δ / 2 / e := min_le_right ..
      nlinarith only [(le_div_iff₀ ep).1 maxU, dp]

end MathlibExt.GameTheory.StrictEffortPayroll

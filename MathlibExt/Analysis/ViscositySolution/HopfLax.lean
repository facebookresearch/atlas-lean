/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Topology.MetricSpace.Bounded
public import MathlibExt.Analysis.ViscositySolution.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Module.FiniteDimension
import MathlibExt.Analysis.Convex.SubgradientAtMinimizer
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Hopf–Lax formula on a finite-dimensional space

The action can be minimized over a fixed compact set of velocities, uniformly in the initial
point and positive time. Convexity gives a one-step comparison for every velocity, and a
minimizing velocity makes the comparison an equality. These give the two viscosity inequalities
by testing along backward straight lines. The compact velocity formula also gives the initial
trace. The final theorem retains the statement and sources of the ATLAS wanted declaration.
-/

@[expose] public section

namespace MathlibExt.Analysis.ViscositySolutionWanted

open Filter Topology Set MathlibExt.Analysis.ViscositySolution
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Dual" => E →L[ℝ] ℝ

private theorem convex_continuous {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {f : F → ℝ} (hf : ConvexOn ℝ univ f) : Continuous f := by
  have h := hf.continuousOn_interior
  rw [interior_univ] at h
  exact continuousOn_univ.mp h

-- Superlinear growth controls the tail of the supremum defining the real-valued conjugate.
private theorem conjugate_bddAbove (H : Dual → ℝ) (hH : Continuous H)
    (hsuper : Tendsto (fun p => H p / ‖p‖) (cocompact Dual) atTop) (v : E) :
    BddAbove (range fun p => p v - H p) := by
  have hlarge : ∀ᶠ p in cocompact Dual, H 0 ≤ H p - p v := by
    filter_upwards [hsuper.eventually (eventually_ge_atTop (‖v‖ + 1)),
      (tendsto_norm_cocompact_atTop (E := Dual)).eventually
        (eventually_ge_atTop (max 1 (H 0)))] with p hp hn
    have hp0 : 0 < ‖p‖ := zero_lt_one.trans_le ((le_max_left _ _).trans hn)
    have h := (le_div_iff₀ hp0).mp hp
    have hv : p v ≤ ‖p‖ * ‖v‖ := (le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs] using p.le_opNorm v)
    have h0 : H 0 ≤ ‖p‖ := (le_max_right _ _).trans hn
    linarith
  have hcont : Continuous (fun p : Dual => H p - p v) :=
    hH.sub (ContinuousLinearMap.apply ℝ ℝ v).continuous
  obtain ⟨p, _, hp⟩ := hcont.continuousOn.exists_isMinOn' isClosed_univ
    (mem_univ (0 : Dual)) (hlarge.filter_mono inf_le_left)
  refine ⟨p v - H p, ?_⟩
  rintro _ ⟨q, rfl⟩
  have h : H p - p v ≤ H q - q v := hp (mem_univ q)
  linarith

private theorem conjugate_convex (H : Dual → ℝ)
    (L : E → ℝ) (hL : ∀ v, L v = ⨆ p : Dual, (p v - H p))
    (hb : ∀ v : E, BddAbove (range fun p : Dual => p v - H p)) : ConvexOn ℝ univ L := by
  have hle (p : Dual) (v : E) : p v - H p ≤ L v := by
    rw [hL]; exact le_ciSup (hb v) p
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb' hab
  rw [hL (a • x + b • y)]
  refine ciSup_le fun p => ?_
  simp only [map_add, map_smul, smul_eq_mul]
  have hx := mul_le_mul_of_nonneg_left (hle p x) ha
  have hy := mul_le_mul_of_nonneg_left (hle p y) hb'
  nlinarith only [hx, hy, congrArg (fun s : ℝ => s * H p) hab]

-- A norm bound on a dual ball supplies a linear lower bound of any positive slope for L.
private theorem conjugate_growth (H : Dual → ℝ) (hH : Continuous H) (L : E → ℝ)
    (hle : ∀ (p : Dual) v, p v - H p ≤ L v) {a : ℝ} (ha : 0 < a) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v, a * ‖v‖ - M ≤ L v := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Dual) a).exists_bound_of_continuousOn
    hH.continuousOn
  have hz : (0 : Dual) ∈ Metric.closedBall (0 : Dual) a := by
    simpa [Metric.mem_closedBall] using ha.le
  have hM0 := (norm_nonneg (H 0)).trans (hM 0 hz)
  refine ⟨M, hM0, fun v => ?_⟩
  by_cases hv : v = 0
  · subst v
    have h0 := hle 0 (0 : E)
    have hH0 : H 0 ≤ M := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM 0 hz)
    simp only [norm_zero, mul_zero, zero_sub] at ⊢
    simp only [ContinuousLinearMap.zero_apply, zero_sub] at h0
    linarith
  · have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let p : Dual := (a / ‖v‖) • InnerProductSpace.toDual ℝ E v
    have hp : ‖p‖ = a := by
      simp only [p, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg ha.le hn.le),
        LinearIsometryEquiv.norm_map]
      exact div_mul_cancel₀ _ hn.ne'
    have hpv : p v = a * ‖v‖ := by
      change (a / ‖v‖) * (InnerProductSpace.toDual ℝ E v) v = _
      rw [InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq]
      field_simp [hn.ne'] <;> ring
    have hpB : p ∈ Metric.closedBall (0 : Dual) a := by
      simp [Metric.mem_closedBall, dist_zero_right, hp]
    have hHp : H p ≤ M := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM p hpB)
    linarith [hle p v]

-- The singleton constrained subgradient theorem supplies a supporting velocity at every p.
private theorem conjugate_support (H : Dual → ℝ) (hc : ConvexOn ℝ univ H)
    (hH : Continuous H) (L : E → ℝ) (hL : ∀ v, L v = ⨆ p : Dual, (p v - H p))
    (hle : ∀ (p : Dual) v, p v - H p ≤ L v) (p : Dual) :
    ∃ v, L v = p v - H p := by
  let d := InnerProductSpace.toDual ℝ E
  let f : E → ℝ := fun x => H (d x)
  have hfc : ConvexOn ℝ univ f := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    simpa only [f, map_add, map_smul] using
      hc.2 (mem_univ (d x)) (mem_univ (d y)) ha hb hab
  let x := d.symm p
  have hx : d x = p := d.apply_symm_apply p
  have hmin : IsMinOn (fun y => f y - (0 : Dual) y) {x} x := by
    intro y hy
    have h : y = x := by simpa using hy
    rw [h]
  obtain ⟨ℓ, hℓ, _⟩ := hfc.exists_subgradient_of_isMinOn_sub (hH.comp d.continuous)
    (convex_singleton x) (0 : Dual) (mem_singleton x) hmin
  let v := d.symm ℓ
  have hv : d v = ℓ := d.apply_symm_apply ℓ
  refine ⟨v, le_antisymm ?_ (hle p v)⟩
  rw [hL]
  refine ciSup_le fun q => ?_
  obtain ⟨y, rfl⟩ := d.surjective q
  have he (z : E) : ℓ z = d z v := by
    rw [← hv]
    change (InnerProductSpace.toDual ℝ E v) z = (InnerProductSpace.toDual ℝ E z) v
    simp only [InnerProductSpace.toDual_apply_apply]
    exact real_inner_comm _ _
  have ht := hℓ y
  change H (d x) + ℓ (y - x) ≤ H (d y) at ht
  rw [hx, map_sub, he y, he x, hx] at ht
  linarith

private theorem backward_slope (φ : E × ℝ → ℝ) (q : E × ℝ) (v : E)
    (hφ : DifferentiableAt ℝ φ q) :
    Tendsto (fun h : ℝ => (φ q - φ (q - h • (v, (1 : ℝ)))) / h)
      (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ φ q (v, 1))) := by
  let d : E × ℝ := (v, 1)
  have hpath : HasDerivAt (fun h : ℝ => q + h • (-d)) (-d) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (-d)).const_add q
  have ht : HasFDerivAt φ (fderiv ℝ φ q) (q + (0 : ℝ) • (-d)) := by
    simpa using hφ.hasFDerivAt
  have hh : HasDerivAt (fun h : ℝ => φ (q + h • (-d))) (fderiv ℝ φ q (-d)) 0 := by
    simpa only [Function.comp_def] using (ht.comp (0 : ℝ) hpath.hasFDerivAt).hasDerivAt
  have hlim := hh.tendsto_slope_zero_right.neg
  simp only [zero_smul, add_zero, smul_eq_mul, map_neg, neg_neg] at hlim
  refine hlim.congr' (Eventually.of_forall (fun h => ?_))
  change -(h⁻¹ * (φ (q + h • (-d)) - φ q)) = (φ q - φ (q - h • d)) / h
  rw [smul_neg, ← sub_eq_add_neg, inv_mul_eq_div, ← neg_div, neg_sub]

private theorem derivative_split (p : E × ℝ →L[ℝ] ℝ) (v : E) :
    p (v, 1) = p (0, 1) + (p.comp (ContinuousLinearMap.inl ℝ E ℝ)) v := by
  have h : (v, (1 : ℝ)) = (0, 1) + (v, 0) := by simp
  calc
    p (v, 1) = p ((0, 1) + (v, 0)) := congrArg p h
    _ = _ := by rw [map_add] <;> rfl

/-- **The Hopf–Lax formula** (Hopf 1965, Lax 1957; J. Calder, *Lecture notes on viscosity
solutions*, version of 30 July 2024, §6.2, which defers the full proof to Evans, *Partial
Differential Equations*, Chapter 10). Let `E` be a finite-dimensional real inner product space,
`H` a convex real-valued Hamiltonian on its continuous dual with `H(p)/‖p‖ → ∞` as `‖p‖ → ∞`,
`L(v) = sup_p (p v - H(p))` its Legendre transform, and `g : E → ℝ` bounded and Lipschitz.
For positive times the real-valued formula
`u(x, t) = inf_y (t L((x - y)/t) + g(y))`
is a viscosity solution of `u_t + H(D_x u) = 0` on `E × (0, ∞)`. The derivative of a test
function on `E × ℝ` is a functional `p`, with time component `p (0, 1)` and space component
`p ∘ inl`.

For every `x ∈ E`, the joint initial trace is `u(x', t) → g(x)` as `(x', t) → (x, 0)` with `t > 0`.
Thus the positive-time solution extends continuously to `t = 0` by assigning the value `g(x)`.
By contrast, evaluating the raw Lean formula at time zero makes its action term vanish, so it
returns `inf_y g(y)`, independent of `x`, which need not equal `g(x)`. Calder also states uniqueness
of the viscosity solution; uniqueness is not part of this theorem. -/
theorem hopfLax_isViscositySolution (H : (E →L[ℝ] ℝ) → ℝ) (hconv : ConvexOn ℝ univ H)
    (hsuper : Tendsto (fun p => H p / ‖p‖) (cocompact (E →L[ℝ] ℝ)) atTop)
    (g : E → ℝ) (hgLip : ∃ K, LipschitzWith K g) (hgb : ∃ C, ∀ x, |g x| ≤ C) :
    let L : E → ℝ := fun v => ⨆ p : E →L[ℝ] ℝ, (p v - H p)
    let u : E × ℝ → ℝ := fun q => ⨅ y : E, (q.2 * L (q.2⁻¹ • (q.1 - y)) + g y)
    IsViscositySolution (fun _ _ p => p (0, 1) + H (p.comp (ContinuousLinearMap.inl ℝ E ℝ)))
        (univ ×ˢ Ioi 0) u ∧
      ∀ x : E, Tendsto u (𝓝[univ ×ˢ Ioi 0] (x, 0)) (𝓝 (g x)) := by
  classical
  dsimp only
  let L : E → ℝ := fun v => ⨆ p : Dual, (p v - H p)
  let u : E × ℝ → ℝ := fun q => ⨅ y : E, (q.2 * L (q.2⁻¹ • (q.1 - y)) + g y)
  let Ω : Set (E × ℝ) := univ ×ˢ Ioi 0
  change IsViscositySolution _ Ω u ∧ ∀ x : E, Tendsto u (𝓝[Ω] (x, 0)) (𝓝 (g x))
  have hΩ : IsOpen Ω := isOpen_univ.prod isOpen_Ioi
  have hH := convex_continuous hconv
  have hL (v : E) : L v = ⨆ p : Dual, (p v - H p) := rfl
  have hB := conjugate_bddAbove H hH hsuper
  have hle (p : Dual) (v : E) : p v - H p ≤ L v := le_ciSup (hB v) p
  have hLc := conjugate_convex H L hL hB
  have hLcont := convex_continuous hLc
  obtain ⟨K, hg⟩ := hgLip
  obtain ⟨Cg, hCg⟩ := hgb
  have hK : 0 ≤ (K : ℝ) := K.2
  obtain ⟨M, hM, hgrowth⟩ := conjugate_growth H hH L hle (a := (K : ℝ) + 1) (by linarith)
  let R : ℝ := M + |L 0| + 1
  have hR : 0 < R := by dsimp [R]; linarith [abs_nonneg (L 0)]
  let V := Metric.closedBall (0 : E) R
  have hV : IsCompact V := isCompact_closedBall _ _
  have hV0 : (0 : E) ∈ V := by simp [V, Metric.mem_closedBall, hR.le]
  letI : Nonempty V := ⟨⟨0, hV0⟩⟩
  have hnorm (v : E) : v ∈ V ↔ ‖v‖ ≤ R := by simp [V, Metric.mem_closedBall, dist_eq_norm]
  let A : (E × ℝ) → E → ℝ := fun q v => q.2 * L v + g (q.1 - q.2 • v)
  let U : E × ℝ → ℝ := fun q => ⨅ v : V, A q v
  have hmin (q : E × ℝ) : ∃ v : V, U q = A q v ∧ ∀ w : V, U q ≤ A q w := by
    have hAc : Continuous (A q) :=
      (hLcont.const_mul q.2).add (hg.continuous.comp (by dsimp only [A]; fun_prop))
    obtain ⟨v, hv, hm⟩ := hV.exists_isMinOn ⟨0, hV0⟩ hAc.continuousOn
    have hb : BddBelow (range fun w : V => A q w) := by
      refine ⟨A q v, ?_⟩
      rintro _ ⟨w, rfl⟩
      exact hm w.2
    have heq : U q = A q v := le_antisymm (ciInf_le hb ⟨v, hv⟩) (le_ciInf fun w => hm w.2)
    exact ⟨⟨v, hv⟩, heq, fun w => heq.le.trans (hm w.2)⟩
  have hglobal (q : E × ℝ) (ht : 0 < q.2) (v : E) : U q ≤ A q v := by
    obtain ⟨_, _, hm⟩ := hmin q
    by_cases hv : v ∈ V
    · exact hm ⟨v, hv⟩
    · have hr : R < ‖v‖ := lt_of_not_ge (fun h => hv ((hnorm v).mpr h))
      have hd := hg.dist_le_mul q.1 (q.1 - q.2 • v)
      rw [Real.dist_eq, dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht] at hd
      have hd' := (le_abs_self _).trans hd
      have hl := mul_le_mul_of_nonneg_left (hgrowth v) ht.le
      have hr' : L 0 ≤ ‖v‖ - M := by dsimp [R] at hr; linarith [le_abs_self (L 0)]
      have hh := mul_le_mul_of_nonneg_left hr' ht.le
      have h0 := hm ⟨0, hV0⟩
      simp only [A, smul_zero, sub_zero] at h0
      change U q ≤ q.2 * L v + g (q.1 - q.2 • v)
      nlinarith only [hd', hl, hh, h0]
  have hu (q : E × ℝ) (ht : 0 < q.2) : u q = U q := by
    have hb : BddBelow (range fun y : E => q.2 * L (q.2⁻¹ • (q.1 - y)) + g y) := by
      refine ⟨q.2 * (-H 0) - Cg, ?_⟩
      rintro _ ⟨y, rfl⟩
      have hl : -H 0 ≤ L (q.2⁻¹ • (q.1 - y)) := by simpa using hle 0 (q.2⁻¹ • (q.1 - y))
      linarith [(abs_le.mp (hCg y)).1, mul_le_mul_of_nonneg_left hl ht.le]
    obtain ⟨v, hv, _⟩ := hmin q
    apply le_antisymm
    · rw [hv]
      have hi : q.2⁻¹ • (q.1 - (q.1 - q.2 • (v : E))) = (v : E) := by
        rw [sub_sub_cancel, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
      simpa only [A, hi] using ciInf_le hb (q.1 - q.2 • (v : E))
    · refine le_ciInf fun y => ?_
      have hi : q.1 - q.2 • (q.2⁻¹ • (q.1 - y)) = y := by
        rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul, sub_sub_cancel]
      simpa only [A, hi] using hglobal q ht (q.2⁻¹ • (q.1 - y))
  have hU0 (x : E) : U (x, 0) = g x := by
    obtain ⟨v, hv, _⟩ := hmin (x, 0)
    simpa [A] using hv
  -- Uniform cost estimates give a continuous extension through time zero.
  obtain ⟨B, hB'⟩ := hV.exists_bound_of_continuousOn hLcont.continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg (L 0)).trans (hB' 0 hV0)
  let C : ℝ≥0 := ⟨B + (K : ℝ) * (1 + R), by positivity⟩
  have hcost (q r : E × ℝ) (v : V) : A q v - A r v ≤ (C : ℝ) * dist q r := by
    have hs : ‖q.1 - r.1‖ ≤ dist q r := by
      rw [← dist_eq_norm, Prod.dist_eq]
      exact le_max_left _ _
    have ht : |q.2 - r.2| ≤ dist q r := by
      rw [← Real.dist_eq, Prod.dist_eq]
      exact le_max_right _ _
    have hnv := (hnorm v).mp v.2
    have hL' : |L v| ≤ B := by simpa only [Real.norm_eq_abs] using hB' v v.2
    have htime : (q.2 - r.2) * L v ≤ dist q r * B := calc
      _ ≤ |(q.2 - r.2) * L v| := le_abs_self _
      _ = |q.2 - r.2| * |L v| := abs_mul _ _
      _ ≤ _ := mul_le_mul ht hL' (abs_nonneg _) dist_nonneg
    have he : (q.1 - q.2 • (v : E)) - (r.1 - r.2 • (v : E)) =
        (q.1 - r.1) - (q.2 - r.2) • (v : E) := by rw [sub_smul]; abel
    have hspace : dist (q.1 - q.2 • (v : E)) (r.1 - r.2 • (v : E)) ≤
        dist q r * (1 + R) := calc
      _ = ‖(q.1 - r.1) - (q.2 - r.2) • (v : E)‖ := by rw [dist_eq_norm, he]
      _ ≤ ‖q.1 - r.1‖ + |q.2 - r.2| * ‖(v : E)‖ := by
        simpa only [norm_smul, Real.norm_eq_abs] using
          norm_sub_le (q.1 - r.1) ((q.2 - r.2) • (v : E))
      _ ≤ dist q r + dist q r * R :=
        add_le_add hs (mul_le_mul ht hnv (norm_nonneg _) dist_nonneg)
      _ = _ := by ring
    have hd := hg.dist_le_mul (q.1 - q.2 • (v : E)) (r.1 - r.2 • (v : E))
    rw [Real.dist_eq] at hd
    have hG := ((le_abs_self _).trans hd).trans (mul_le_mul_of_nonneg_left hspace hK)
    change q.2 * L v + g (q.1 - q.2 • (v : E)) -
      (r.2 * L v + g (r.1 - r.2 • (v : E))) ≤ (B + (K : ℝ) * (1 + R)) * dist q r
    nlinarith only [htime, hG]
  have hLip : LipschitzWith C U := by
    have hdiff (q r : E × ℝ) : U q - U r ≤ (C : ℝ) * dist q r := by
      obtain ⟨v, hv, _⟩ := hmin r
      obtain ⟨_, _, hq⟩ := hmin q
      linarith [hcost q r v, hq v]
    apply LipschitzWith.of_dist_le_mul
    intro q r
    rw [Real.dist_eq, abs_le]
    have h := hdiff r q
    rw [dist_comm r q] at h
    exact ⟨by linarith, hdiff q r⟩
  have heq : EqOn u U Ω := fun q hq => hu q hq.2
  have hcont : ContinuousOn u Ω := hLip.continuous.continuousOn.congr heq
  -- Convexity of the action combines the short first step with an optimal earlier velocity.
  have hstep (q : E × ℝ) (v : E) {s : ℝ} (hs : 0 < s) (hst : s < q.2) :
      U q ≤ s * L v + U (q - s • (v, (1 : ℝ))) := by
    let r : E × ℝ := q - s • (v, 1)
    have hr1 : r.1 = q.1 - s • v := rfl
    have hr2 : r.2 = q.2 - s := by simp [r]
    have ht : 0 < q.2 := hs.trans hst
    obtain ⟨w, hw, _⟩ := hmin r
    let a := s / q.2
    let b := (q.2 - s) / q.2
    have ha : 0 ≤ a := (div_pos hs ht).le
    have hb : 0 ≤ b := (div_pos (sub_pos.mpr hst) ht).le
    have hab : a + b = 1 := by dsimp [a, b]; field_simp [ht.ne'] <;> ring
    have hta : q.2 * a = s := by dsimp [a]; field_simp [ht.ne'] <;> ring
    have htb : q.2 * b = q.2 - s := by dsimp [b]; field_simp [ht.ne'] <;> ring
    have hcx := hLc.2 (mem_univ v) (mem_univ (w : E)) ha hb hab
    have hc : L (a • v + b • (w : E)) ≤ a * L v + b * L w := hcx
    have harg : q.1 - q.2 • (a • v + b • (w : E)) = r.1 - r.2 • (w : E) := by
      simp only [smul_add, smul_smul, hta, htb, hr1, hr2]
      abel
    have hmul := mul_le_mul_of_nonneg_left hc ht.le
    simp only [mul_add, ← mul_assoc, hta, htb] at hmul
    calc
      U q ≤ A q (a • v + b • (w : E)) := hglobal q ht _
      _ ≤ s * L v + U r := by
        rw [hw]
        simp only [A]
        rw [harg, hr2]
        linarith only [hmul]
  have hback (q : E × ℝ) (v : E) (hv : U q = A q v) {s : ℝ} (hst : s < q.2) :
      U (q - s • (v, (1 : ℝ))) ≤ U q - s * L v := by
    let r : E × ℝ := q - s • (v, 1)
    have hr1 : r.1 = q.1 - s • v := rfl
    have hr2 : r.2 = q.2 - s := by simp [r]
    have hrt : 0 < r.2 := by rw [hr2]; exact sub_pos.mpr hst
    have harg : r.1 - r.2 • v = q.1 - q.2 • v := by rw [hr1, hr2, sub_smul]; abel
    calc
      U r ≤ A r v := hglobal r hrt v
      _ = U q - s * L v := by rw [hv]; simp only [A, harg, hr2]; ring
  have hpath (q : E × ℝ) (v : E) :
      Tendsto (fun s : ℝ => q - s • (v, (1 : ℝ))) (𝓝 0) (𝓝 q) := by
    have hc : Continuous (fun s : ℝ => q - s • (v, (1 : ℝ))) := by fun_prop
    simpa using hc.tendsto (0 : ℝ)
  refine ⟨⟨⟨fun q hq => (hcont q hq).upperSemicontinuousWithinAt, ?_⟩,
    ⟨fun q hq => (hcont q hq).lowerSemicontinuousWithinAt, ?_⟩⟩, ?_⟩
  · intro q hq φ hφ hmax
    let p := (fderiv ℝ φ q).comp (ContinuousLinearMap.inl ℝ E ℝ)
    have hqt : 0 < q.2 := hq.2
    obtain ⟨v, hsup⟩ := conjugate_support H hconv hH L hL hle p
    have hloc := (hpath q v).eventually (hmax.isLocalMax (hΩ.mem_nhds hq))
    have hd : fderiv ℝ φ q (v, 1) ≤ L v := by
      apply le_of_tendsto (backward_slope φ q v ((hφ.differentiable one_ne_zero) q))
      filter_upwards [Ioo_mem_nhdsGT hqt, hloc.filter_mono nhdsWithin_le_nhds] with s hs htouch
      have hs0 : 0 < s := hs.1
      have hst : s < q.2 := hs.2
      let r : E × ℝ := q - s • (v, 1)
      have hr : 0 < r.2 := by simpa [r] using sub_pos.mpr hst
      change u r - φ r ≤ u q - φ q at htouch
      rw [hu q hqt, hu r hr] at htouch
      have hm : U q ≤ s * L v + U r := hstep q v hs0 hst
      apply (div_le_iff₀ hs0).mpr
      change φ q - φ r ≤ L v * s
      linarith
    rw [derivative_split] at hd
    change fderiv ℝ φ q (0, 1) + p v ≤ L v at hd
    rw [hsup] at hd
    change fderiv ℝ φ q (0, 1) + H p ≤ 0
    linarith
  · intro q hq φ hφ hmin'
    let p := (fderiv ℝ φ q).comp (ContinuousLinearMap.inl ℝ E ℝ)
    have hqt : 0 < q.2 := hq.2
    obtain ⟨v, hv, _⟩ := hmin q
    have hloc := (hpath q v).eventually (hmin'.isLocalMin (hΩ.mem_nhds hq))
    have hd : L v ≤ fderiv ℝ φ q ((v : E), 1) := by
      apply ge_of_tendsto (backward_slope φ q v ((hφ.differentiable one_ne_zero) q))
      filter_upwards [Ioo_mem_nhdsGT hqt, hloc.filter_mono nhdsWithin_le_nhds] with s hs htouch
      have hs0 : 0 < s := hs.1
      have hst : s < q.2 := hs.2
      let r : E × ℝ := q - s • ((v : E), 1)
      have hr : 0 < r.2 := by simpa [r] using sub_pos.mpr hst
      change u q - φ q ≤ u r - φ r at htouch
      rw [hu q hqt, hu r hr] at htouch
      have hm : U r ≤ U q - s * L v := hback q v hv hst
      apply (le_div_iff₀ hs0).mpr
      change L v * s ≤ φ q - φ r
      linarith
    rw [derivative_split] at hd
    change L v ≤ fderiv ℝ φ q (0, 1) + p v at hd
    change 0 ≤ fderiv ℝ φ q (0, 1) + H p
    linarith [hle p v]
  · intro x
    have hlim : Tendsto U (𝓝[Ω] (x, 0)) (𝓝 (U (x, 0))) :=
      (hLip.continuous.tendsto (x, (0 : ℝ))).mono_left nhdsWithin_le_nhds
    rw [hU0 x] at hlim
    exact hlim.congr' (self_mem_nhdsWithin.mono (fun q hq => (heq hq).symm))

end MathlibExt.Analysis.ViscositySolutionWanted

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.MaximalSolution
public import MathlibExt.Dynamics.LaSalle
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Dynamics.Flow
public import Mathlib.Dynamics.OmegaLimit
public import Mathlib.Topology.MetricSpace.Lipschitz
import MathlibExt.Analysis.ODE.LaSalle
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Forward invariance of compact sublevel sets and LaSalle's principle

Let `x' = f(t, x)` be an ODE on an open set `D` of a real Banach space `E`, with `f` continuous
on `ℝ × D` and locally Lipschitz in the state, uniformly in time. Let `V` be `C¹` on `D` with
`DV(x)[f(t, x)] ≤ 0` for `t ≥ t₀`, and let the sublevel set `K = {x ∈ D | V x ≤ c}` be compact.
`compact_sublevel_forward_invariance_lasalle` proves two things.

1. For every `x₀ ∈ K` there is a solution `x` on `[t₀, ∞)` with `x(t₀) = x₀`; it keeps `V`
   nonincreasing and stays in `K`.
2. If `f` is autonomous, `f(t, x) = g(x)` with `g` Lipschitz on `K`, and `t₀ = 0`, the solutions
   form a continuous semiflow `Flow ℝ≥0 ↥K`, `V` is nonincreasing along its orbits, and
   LaSalle's invariance principle holds: every ω-limit set is nonempty and lies in the largest
   forward-invariant subset of the set of points whose orbits keep `V` constant, which attracts
   every orbit.

## Main results

* `compact_sublevel_forward_invariance_lasalle`: both parts.

## Implementation notes

Part 1. `MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_maximal_solution_exit_compact` on
`ℝ × D` gives a maximal solution on an open interval `I ∋ t₀`, with values in `D`. By the chain
rule (`V` is differentiable on the open set `D`), `V ∘ x` has derivative
`DV(x(t))[f(t, x(t))] ≤ 0` for `t ≥ t₀`. So `V(x(t)) ≤ V(x(t₀)) ≤ c`, that is `x(t) ∈ K`, for
`t ∈ I` with `t ≥ t₀`. If `I` had a right endpoint `b`, the graph of the solution would stay in
the compact set `[t₀, b] × K` of `ℝ × D` up to `b`, which the exit property of the maximal
solution excludes; so `I` contains `[t₀, ∞)`.

Part 2. The semiflow sends `(t, x₀)` to the value at time `t` of a solution from part 1. For
two such solutions `γ`, `φ`, Grönwall's bound along the tail
(`MathlibExt.Analysis.ODE.dist_shift_le`, as `g` is Lipschitz on `K`) gives
`‖γ(t + s) - φ(s)‖ ≤ ‖γ(t) - φ(0)‖ e^{L s}`. With `φ` the solution from `γ(t)` this is the
semigroup law `ϕ (s + t) = ϕ s ∘ ϕ t`; with `t = 0` it is `‖ϕ s x - ϕ s y‖ ≤ e^{L s} ‖x - y‖`,
which with `‖ϕ s x - ϕ t x‖ ≤ B |s - t|`, where `B` bounds `‖g‖` on the compact set `K`, gives
joint continuity. The LaSalle conclusions are `Flow.lasalle` on the compact space `↥K`.

The helper `exists_forward_solution` (part 1) is private.

## References

* E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*, 2nd ed.,
  Texts in Applied Mathematics 6, Springer, New York, 1998: Proposition C.3.6 (p. 481), for
  maximal solutions in `ℝⁿ` that stay in a compact set, and Lemma 5.7.8 (p. 226), a weak form of
  LaSalle's invariance principle.
* J. P. LaSalle, *Some extensions of Liapunov's second method*, IRE Trans. Circuit Theory 7
  (1960) 520–527: LaSalle's invariance principle, which gives the ω-limit conclusions, applied
  here through `Flow.lasalle`.

The non-autonomous continuation and invariance argument, the Banach-space form and the
semiflow construction are derived here.
-/

open Filter Set
open scoped NNReal omegaLimit

@[expose] public section

namespace MathlibExt.Analysis.ODE.CompactSublevelLaSalle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- Part 1: a maximal solution starting in the compact sublevel set `K` at time `t₀` exists on
-- `[t₀, ∞)`, keeps `V` nonincreasing and stays in `K`.
private theorem exists_forward_solution [CompleteSpace E] {D : Set E} (hD : IsOpen D)
    {f : ℝ × E → E} (hf : ContinuousOn f (univ ×ˢ D))
    (hlip : ∀ p ∈ univ ×ˢ D, ∃ C : NNReal, ∃ s ∈ nhds p,
      ∀ t : ℝ, ∀ u w : E, (t, u) ∈ s ∩ (univ ×ˢ D) → (t, w) ∈ s ∩ (univ ×ˢ D) →
        dist (f (t, u)) (f (t, w)) ≤ C * dist u w)
    {V : E → ℝ} (hV : ContDiffOn ℝ 1 V D) {c : ℝ} {K : Set E} (hK : K = {x ∈ D | V x ≤ c})
    (hKc : IsCompact K) {t₀ : ℝ}
    (hVdot : ∀ t ∈ Ici t₀, ∀ x ∈ D, (fderiv ℝ V x) (f (t, x)) ≤ 0) {x₀ : E} (hx₀ : x₀ ∈ K) :
    ∃ x : ℝ → E, x t₀ = x₀ ∧
      (∀ t ∈ Ici t₀, (t, x t) ∈ univ ×ˢ D ∧ HasDerivAt x (f (t, x t)) t) ∧
      AntitoneOn (fun t => V (x t)) (Ici t₀) ∧
      ∀ t ∈ Ici t₀, x t ∈ K := by
  have hKD : K ⊆ D := by rw [hK]; exact fun x hx => hx.1
  obtain ⟨I, x, hx0, -, ht₀I, hIc, hsol, hexit⟩ :=
    MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_maximal_solution_exit_compact
      (univ ×ˢ D) f t₀ x₀ (isOpen_univ.prod hD) ⟨trivial, hKD hx₀⟩ hf hlip
  set J := I ∩ Ici t₀ with hJ_def
  have hJc : Convex ℝ J :=
    ((⟨fun a ha b hb => hIc a ha b hb⟩ : I.OrdConnected).inter ordConnected_Ici).convex
  -- the chain rule for `V ∘ x`
  have hderiv : ∀ t ∈ I, HasDerivAt (fun s => V (x s)) (fderiv ℝ V (x t) (f (t, x t))) t := by
    intro t ht
    have hxD : x t ∈ D := (hsol t ht).1.2
    have hVd : DifferentiableAt ℝ V (x t) :=
      (hV.differentiableOn one_ne_zero (x t) hxD).differentiableAt (hD.mem_nhds hxD)
    exact hVd.hasFDerivAt.comp_hasDerivAt t (hsol t ht).2
  -- `V ∘ x` is nonincreasing on `I ∩ [t₀, ∞)`
  have hanti : AntitoneOn (fun s => V (x s)) J := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos hJc
      (fun t ht => (hderiv t ht.1).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht).1).hasDerivWithinAt) fun t ht => ?_
    exact hVdot t (interior_subset ht).2 (x t) (hsol t (interior_subset ht).1).1.2
  -- so the solution stays in `K` there
  have hmemK : ∀ t ∈ J, x t ∈ K := by
    intro t ht
    have h1 : V (x t) ≤ V (x t₀) := hanti ⟨ht₀I, le_rfl⟩ ht ht.2
    have h2 : x₀ ∈ {x ∈ D | V x ≤ c} := hK ▸ hx₀
    rw [hK]
    refine ⟨(hsol t ht.1).1.2, ?_⟩
    rw [hx0] at h1
    linarith [h2.2]
  -- the interval of existence contains `[t₀, ∞)`
  have hIci : Ici t₀ ⊆ I := by
    intro b hb
    by_contra hbI
    have hJb : ∀ t ∈ J, t < b := by
      intro t ht
      by_contra htb
      push Not at htb
      exact hbI (hIc t₀ ht₀I t ht.1 ⟨hb, htb⟩)
    obtain ⟨c', hc'I, hc'⟩ := (hexit (Icc t₀ b ×ˢ K) (isCompact_Icc.prod hKc)
      fun p hp => ⟨trivial, hKD hp.2⟩).1
    have htI : max c' t₀ ∈ I := by
      rcases le_total c' t₀ with h | h
      · rw [max_eq_right h]; exact ht₀I
      · rw [max_eq_left h]; exact hc'I
    have htJ : max c' t₀ ∈ J := ⟨htI, le_max_right _ _⟩
    exact hc' _ htI (le_max_left _ _)
      ⟨⟨le_max_right _ _, (hJb _ htJ).le⟩, hmemK _ htJ⟩
  have hJ : ∀ t ∈ Ici t₀, t ∈ J := fun t ht => ⟨hIci ht, ht⟩
  exact ⟨x, hx0, fun t ht => hsol t (hIci ht), hanti.mono fun t ht => hJ t ht,
    fun t ht => hmemK t (hJ t ht)⟩

/-- **Forward invariance of compact sublevel sets and LaSalle's principle.** Let `E` be a real
Banach space, `D ⊆ E` open, and `f : ℝ × E → E` continuous on `ℝ × D` and locally Lipschitz in
the state, uniformly in time.
Let `V : D → ℝ` be `C¹` (encoded as `V : E → ℝ` with `ContDiffOn ℝ 1 V D`), `c ∈ ℝ`, and
suppose the sublevel set `K = {x ∈ D : V x ≤ c}` is compact. Fix `t₀ ∈ ℝ` with
`DV(x)[f(t, x)] ≤ 0` for all `t ≥ t₀` and `x ∈ D`. Then (1) for every `x₀ ∈ K` there is a
solution `x` of `x' = f(t, x)` on all of `[t₀, ∞)` with `x(t₀) = x₀` and values in `D`, along
which `t ↦ V(x(t))` is nonincreasing and `x(t) ∈ K` for all `t ≥ t₀`; (2) if moreover `f`
is autonomous and Lipschitz on `K`, then for `t₀ = 0` the time-`t` maps form a continuous
semiflow `ϕ` on `K` with `V` nonincreasing along orbits, and for every `x₀ ∈ K` the ω-limit
set of `x₀` is nonempty and contained in `M` (the largest forward-invariant subset of
`Z`, the set of `y ∈ K` with `V` constant along the orbit of `y`), with the orbit eventually
entering every open neighbourhood of `M` in `K`.

The source's version: Sontag works in finite dimension. His Proposition C.3.6 states, for a
vector field on an open subset of `ℝⁿ`, that a maximal solution that stays in a compact subset of
the state space is defined for all later times. His Lemma 5.7.8 states that, for a system without
controls and a `C¹` function `V` meeting the first two conditions of his definition of a Lyapunov
function, `∇V · f ≤ 0` together with the condition that only the equilibrium keeps
`∇V · f ≡ 0` along a trajectory on `[0, ∞)` makes `V` a Lyapunov function; he calls this a weak
version of LaSalle's invariance principle.

Source: E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
2nd ed., Texts in Applied Mathematics 6, Springer, New York, 1998, numbering of the author's
online copy of this edition (the version read): Proposition C.3.6 (p. 481) and Lemma 5.7.8
(p. 226). The ω-limit conclusions are LaSalle's invariance principle: J. P. LaSalle, "Some
extensions of Liapunov's second method", IRE Trans. Circuit Theory 7 (1960) 520–527. The
non-autonomous continuation and invariance argument, the Banach-space form and the semiflow
construction are derived here. -/
theorem compact_sublevel_forward_invariance_lasalle
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {D : Set E} (hD : IsOpen D)
    (f : ℝ × E → E) (hf : ContinuousOn f (univ ×ˢ D))
    (hlip : ∀ p ∈ univ ×ˢ D, ∃ C : NNReal, ∃ s ∈ nhds p,
      ∀ t : ℝ, ∀ u w : E, (t, u) ∈ s ∩ (univ ×ˢ D) → (t, w) ∈ s ∩ (univ ×ˢ D) →
        dist (f (t, u)) (f (t, w)) ≤ C * dist u w)
    (V : E → ℝ) (hV : ContDiffOn ℝ 1 V D)
    (c : ℝ) (K : Set E) (hK : K = {x ∈ D | V x ≤ c}) (hKc : IsCompact K)
    (t₀ : ℝ)
    (hVdot : ∀ t ∈ Ici t₀, ∀ x ∈ D, (fderiv ℝ V x) (f (t, x)) ≤ 0) :
    (∀ x₀ ∈ K, ∃ x : ℝ → E, x t₀ = x₀ ∧
      (∀ t ∈ Ici t₀, (t, x t) ∈ univ ×ˢ D ∧ HasDerivAt x (f (t, x t)) t) ∧
      AntitoneOn (fun t => V (x t)) (Ici t₀) ∧
      ∀ t ∈ Ici t₀, x t ∈ K) ∧
    ∀ g : E → E, (∀ (t : ℝ) (x : E), f (t, x) = g x) →
      ∀ L : NNReal, LipschitzOnWith L g K → t₀ = 0 →
      ∃ ϕ : Flow ℝ≥0 ↥K,
        (∀ x₀ : ↥K, ∀ t : ℝ≥0, ∃ x : ℝ → E, x 0 = ↑x₀ ∧
          (∀ s ∈ Ici (0 : ℝ), (s, x s) ∈ univ ×ˢ D ∧ HasDerivAt x (f (s, x s)) s) ∧
          ↑(ϕ t x₀) = x ↑t) ∧
        (∀ x₀ : ↥K, Antitone fun t : ℝ≥0 => V ↑(ϕ t x₀)) ∧
        ∀ x₀ : ↥K, (ω⁺ ϕ {x₀}).Nonempty ∧
          ω⁺ ϕ {x₀} ⊆ {y : ↥K | ∀ t : ℝ≥0,
            ϕ t y ∈ {z : ↥K | ∀ s : ℝ≥0, V ↑(ϕ s z) = V ↑z}} ∧
          ∀ U : Set ↥K, IsOpen U →
            {y : ↥K | ∀ t : ℝ≥0,
              ϕ t y ∈ {z : ↥K | ∀ s : ℝ≥0, V ↑(ϕ s z) = V ↑z}} ⊆ U →
            ∀ᶠ t in atTop, ϕ t x₀ ∈ U := by
  have hKD : K ⊆ D := by rw [hK]; exact fun x hx => hx.1
  have part1 := fun x₀ (hx₀ : x₀ ∈ K) =>
    exists_forward_solution hD hf hlip hV hK hKc hVdot hx₀
  refine ⟨part1, fun g hfg L hL ht₀ => ?_⟩
  subst ht₀
  -- a solution from every point of `K`
  choose sol hsol0 hsolD hsolV hsolK using fun x₀ : ↥K => part1 x₀ x₀.2
  have hsolg : ∀ x₀ : ↥K, ∀ s ∈ Ici (0 : ℝ), HasDerivAt (sol x₀) (g (sol x₀ s)) s :=
    fun x₀ s hs => hfg s (sol x₀ s) ▸ (hsolD x₀ s hs).2
  have hcurve : ∀ x₀ : ↥K, IsIntegralCurveOn (sol x₀) (fun _ => g) (Ici 0) :=
    fun x₀ s hs => (hsolg x₀ s hs).hasDerivWithinAt
  -- Grönwall along the tail (`MathlibExt.Analysis.ODE.dist_shift_le`)
  have hshift : ∀ x₀ y₀ : ↥K, ∀ {t s : ℝ}, 0 ≤ t → 0 ≤ s →
      dist (sol x₀ (t + s)) (sol y₀ s) ≤ dist (sol x₀ t) (sol y₀ 0) * Real.exp (L * s) :=
    fun x₀ y₀ _ _ ht hs => MathlibExt.Analysis.ODE.dist_shift_le hL (hcurve x₀)
      (fun τ hτ => hsolK x₀ τ hτ) (hcurve y₀) (fun τ hτ => hsolK y₀ τ hτ) ht hs
  -- a bound for `‖g‖` on `K`
  have hgc : ContinuousOn g K := by
    have h := hf.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y hy => (⟨trivial, hKD hy⟩ : ((0 : ℝ), y) ∈ univ ×ˢ D))
    exact h.congr fun y _ => (hfg 0 y).symm
  obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn hgc
  -- joint continuity of `(t, x₀) ↦ x(t)`
  have hcont : Continuous fun p : ℝ≥0 × ↥K => sol p.2 (p.1 : ℝ) := by
    rw [Metric.continuous_iff]
    rintro ⟨t, x⟩ ε hε
    set B' := max B 0 with hB'
    set M := Real.exp (L * ((t : ℝ) + 1)) with hM_def
    have hM : 0 < M := Real.exp_pos _
    have hB'0 : 0 ≤ B' := le_max_right _ _
    refine ⟨min 1 (ε / (2 * (M + B' + 1))), lt_min one_pos (by positivity), ?_⟩
    rintro ⟨s, y⟩ hd
    have hd1 : dist (s, y) (t, x) < 1 := lt_of_lt_of_le hd (min_le_left _ _)
    have hd2 : dist (s, y) (t, x) * (2 * (M + B' + 1)) < ε :=
      (lt_div_iff₀ (by positivity)).1 (lt_of_lt_of_le hd (min_le_right _ _))
    have hds : |(s : ℝ) - t| ≤ dist (s, y) (t, x) := by
      rw [← NNReal.dist_eq]; exact le_max_left _ _
    have hdy : dist (y : E) x ≤ dist (s, y) (t, x) := by
      rw [← Subtype.dist_eq]; exact le_max_right _ _
    -- Grönwall at time `s`
    have hG : dist (sol y s) (sol x s) ≤ dist (y : E) x * Real.exp (L * s) := by
      have h := hshift y x le_rfl s.2
      rwa [zero_add, hsol0, hsol0] at h
    -- the solution from `x` moves at speed at most `B'`
    have hT : dist (sol x s) (sol x t) ≤ B' * |(s : ℝ) - t| := by
      rw [dist_eq_norm, ← Real.norm_eq_abs]
      exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun τ hτ => (hsolg x τ hτ).hasDerivWithinAt)
        (fun τ hτ => (hB _ (hsolK x τ hτ)).trans (le_max_left _ _)) (convex_Ici 0) t.2 s.2
    have hexp : Real.exp (L * s) ≤ M := by
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ L.2)
      have := (abs_lt.1 (lt_of_le_of_lt hds hd1)).2
      linarith
    have h1 : dist (y : E) x * Real.exp (L * s) ≤ dist (s, y) (t, x) * M :=
      mul_le_mul hdy hexp (Real.exp_pos _).le dist_nonneg
    have h2 : B' * |(s : ℝ) - t| ≤ B' * dist (s, y) (t, x) := mul_le_mul_of_nonneg_left hds hB'0
    calc dist (sol y s) (sol x t) ≤ dist (sol y s) (sol x s) + dist (sol x s) (sol x t) :=
          dist_triangle _ _ _
      _ ≤ dist (s, y) (t, x) * M + B' * dist (s, y) (t, x) := by linarith
      _ < ε := by nlinarith [dist_nonneg (x := (s, y)) (y := (t, x))]
  -- the semiflow
  let ϕ : Flow ℝ≥0 ↥K :=
    { toFun := fun t x₀ => ⟨sol x₀ t, hsolK x₀ t t.2⟩
      cont' := hcont.subtype_mk _
      map_add' := fun t₁ t₂ x₀ => by
        refine Subtype.ext ?_
        let y₀ : ↥K := ⟨sol x₀ t₂, hsolK x₀ t₂ t₂.2⟩
        have h := hshift x₀ y₀ t₂.coe_nonneg t₁.coe_nonneg
        have h0 : sol y₀ 0 = sol x₀ t₂ := hsol0 y₀
        rw [h0, dist_self, zero_mul] at h
        change sol x₀ ((t₁ + t₂ : ℝ≥0) : ℝ) = sol y₀ t₁
        rw [NNReal.coe_add, add_comm]
        exact dist_le_zero.1 h
      map_zero' := fun x₀ => Subtype.ext (by simpa using hsol0 x₀) }
  have hanti : ∀ x₀ : ↥K, Antitone fun t : ℝ≥0 => V ↑(ϕ t x₀) :=
    fun x₀ t₁ t₂ h => hsolV x₀ t₁.2 t₂.2 (NNReal.coe_le_coe.2 h)
  have hVc : Continuous fun z : ↥K => V z :=
    (hV.continuousOn.mono hKD).comp_continuous continuous_subtype_val fun z => z.2
  have : CompactSpace ↥K := isCompact_iff_compactSpace.1 hKc
  exact ⟨ϕ, fun x₀ t => ⟨sol x₀, hsol0 x₀, hsolD x₀, rfl⟩, hanti, fun x₀ =>
    Flow.lasalle ϕ hVc isCompact_univ (fun _ => mem_univ _) (hanti x₀) fun _ _ hy => hy⟩

end MathlibExt.Analysis.ODE.CompactSublevelLaSalle

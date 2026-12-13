/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Assortative matching with large firms: the economy and the efficiency of equilibria

Eeckhout and Kircher's assignment economy: firms of type `y` spread one unit of a resource, such
as a manager's time, over workers of types `x` at chosen intensities `θ`, workers per unit of
resource, and produce `F (x, y, θ r, r)` from resources `r`. `assignmentEconomy E` defines the
notions of the economy `E`: output per unit of resource, the firm's problem, feasible allocations,
equilibrium, the type allocation and assortative matching. `integral_le_integral_of_isEquilibrium`
shows that, under conditions on profits, wages and the use of resources, an equilibrium
allocation maximizes total output among feasible allocations for which output per unit of
resource is integrable.

## Implementation notes

* Types, intensities and wages live in `ℝ≥0`. A resource allocation is a measure on `[0, ∞)³`
  with coordinates `(x, y, θ)`, as in the planned page; the source describes each firm's choice
  by distribution functions instead.
* `F` is twice continuously differentiable on `(0, ∞)⁴`, not up to the boundary. Differentiability
  up to the boundary would make `F₃` continuous at `l = 0`, so `lim_{l → 0} F₃` would be finite,
  against the Inada condition `lim_{l → 0} F₃ = ∞`; no output function would qualify. The test file
  builds the economy with `F (x, y, l, r) = √(l r)`, which meets every condition.
* The Inada limits, and the monotonicity and concavity in each quantity, are required with the
  other coordinates positive, as the source states them (`x, y, r > 0` for the limits).
* "Almost all firm types" in assortative matching refers to the firm-type distribution `Hf`: an
  `Hf`-null set of firm types is set aside. Market clearing holds on every interval of worker
  types at each point of which the wage is positive; the source asks for it where the wage is
  positive almost everywhere. The functions `μ` and `θ` of differentially assortative matching
  are defined and differentiable on `[0, ∞)`.
* The efficiency theorem is derived here: the source invokes the first welfare theorem. Output is
  at most profit plus wage bill, `f (x, y, θ) ≤ π y + θ w x`, with equality on the support of an
  equilibrium allocation, which carries the allocation. Integrating, the firm marginal at most
  `Hf` and the workers hired at most `Hw` bound the total output of any feasible allocation under
  which $f$ is integrable by `∫ π dHf + ∫ w dHw`, and full use of resources where profits are
  positive, with market clearing where wages are positive, gives the equilibrium allocation
  exactly this output.

Helpers are undocumented.

## References

* J. Eeckhout and P. Kircher, *Assortative matching with large firms*, Econometrica 86 (2018),
  85–132: Section 2, pp. 88–92 (the economy, the firm's problem (3), feasibility (4),
  Definition 1, assortative matching), p. 94, and p. 118, the proof of Proposition 1, Part I.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace Domains.Economics.LargeFirmSorting

-- The primitives of an assignment economy with large firms: the distributions `Hw` of worker
-- types and `Hf` of firm types on `[0, ∞)`, and the output function `F (x, y, l, r)` with the
-- conditions the definition imposes on it. `F` is given on `ℝ⁴`; the conditions involve only its
-- values on `[0, ∞)⁴`. It is left without a docstring on purpose, so that `assignmentEconomy` is
-- the one documented definition of the economy.
@[nolint docBlame]
structure LargeFirmEconomy where
  /-- `Hw`, the distribution of worker types `x ∈ [0, ∞)`. -/
  Hw : Measure ℝ≥0
  /-- `Hf`, the distribution of firm types `y ∈ [0, ∞)`. -/
  Hf : Measure ℝ≥0
  /-- `Hw` is finite. -/
  [isFiniteMeasure_Hw : IsFiniteMeasure Hw]
  /-- `Hf` is finite. -/
  [isFiniteMeasure_Hf : IsFiniteMeasure Hf]
  /-- `F (x, y, l, r)`, the output of a firm of type `y` that puts resources `r` on `l` workers of
  type `x`. -/
  F : ℝ × ℝ × ℝ × ℝ → ℝ
  /-- `F` is twice continuously differentiable on `(0, ∞)⁴`. -/
  contDiffOn : ContDiffOn ℝ 2 F (Ioi 0 ×ˢ Ioi 0 ×ˢ Ioi 0 ×ˢ Ioi 0)
  /-- Constant returns in the quantities: `F (x, y, c l, c r) = c F (x, y, l, r)` for `c > 0`. -/
  homogeneous : ∀ x y l r : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ l → 0 ≤ r → ∀ c : ℝ, 0 < c →
    F (x, y, c * l, c * r) = c * F (x, y, l, r)
  /-- `F₃₃ < 0` on `(0, ∞)⁴`. -/
  deriv_deriv_labor_neg : ∀ x y l r : ℝ, 0 < x → 0 < y → 0 < l → 0 < r →
    deriv (fun l => deriv (fun l' => F (x, y, l', r)) l) l < 0
  /-- `F` is positive on `(0, ∞)⁴`. -/
  pos : ∀ x y l r : ℝ, 0 < x → 0 < y → 0 < l → 0 < r → 0 < F (x, y, l, r)
  /-- `F` is strictly increasing in `l` on `(0, ∞)` for `x, y, r > 0`. -/
  strictMonoOn_labor : ∀ x y r : ℝ, 0 < x → 0 < y → 0 < r →
    StrictMonoOn (fun l => F (x, y, l, r)) (Ioi 0)
  /-- `F` is strictly increasing in `r` on `(0, ∞)` for `x, y, l > 0`. -/
  strictMonoOn_resource : ∀ x y l : ℝ, 0 < x → 0 < y → 0 < l →
    StrictMonoOn (fun r => F (x, y, l, r)) (Ioi 0)
  /-- `F` is strictly concave in `l` on `(0, ∞)` for `x, y, r > 0`. -/
  strictConcaveOn_labor : ∀ x y r : ℝ, 0 < x → 0 < y → 0 < r →
    StrictConcaveOn ℝ (Ioi 0) (fun l => F (x, y, l, r))
  /-- `F` is strictly concave in `r` on `(0, ∞)` for `x, y, l > 0`. -/
  strictConcaveOn_resource : ∀ x y l : ℝ, 0 < x → 0 < y → 0 < l →
    StrictConcaveOn ℝ (Ioi 0) (fun r => F (x, y, l, r))
  /-- No output without resources: `F (x, y, l, 0) = 0`. -/
  zero_resource : ∀ x y l : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ l → F (x, y, l, 0) = 0
  /-- `F₃ → ∞` as `l → 0⁺`, for `x, y, r > 0`. -/
  tendsto_deriv_labor_zero : ∀ x y r : ℝ, 0 < x → 0 < y → 0 < r →
    Tendsto (fun l => deriv (fun l' => F (x, y, l', r)) l) (𝓝[>] 0) atTop
  /-- `F₃ → 0` as `l → ∞`, for `x, y, r > 0`. -/
  tendsto_deriv_labor_atTop : ∀ x y r : ℝ, 0 < x → 0 < y → 0 < r →
    Tendsto (fun l => deriv (fun l' => F (x, y, l', r)) l) atTop (𝓝 0)

attribute [instance] LargeFirmEconomy.isFiniteMeasure_Hw LargeFirmEconomy.isFiniteMeasure_Hf

-- The notions defined in the economy `E`: output per unit of resource, the firm's problem,
-- feasibility, equilibrium, the type allocation and assortative matching. A resource allocation
-- is a measure on `[0, ∞)³` with coordinates `(x, y, θ)`: worker type, firm type, intensity. The
-- record constrains nothing; `assignmentEconomy` defines its entries. It is left without a
-- docstring on purpose, so that `assignmentEconomy` is the one documented definition.
@[nolint docBlame]
structure AssignmentNotions (E : LargeFirmEconomy) where
  /-- `f x y θ`, the output per unit of resource at intensity `θ`. -/
  f : ℝ≥0 → ℝ≥0 → ℝ≥0 → ℝ
  /-- `F (x, y, l, r) = r f (x, y, l / r)` for `r > 0`. -/
  F_eq : ∀ x y l r : ℝ≥0, 0 < r → E.F (x, y, l, r) = r * f x y (l / r)
  /-- `SolvesFirmProblem w y x θ`: `(x, θ)` maximizes `f x' y θ' - θ' w x'` over `x', θ' ≥ 0`. -/
  SolvesFirmProblem : (ℝ≥0 → ℝ≥0) → ℝ≥0 → ℝ≥0 → ℝ≥0 → Prop
  /-- `Feasible R`: the firm marginal of `R` is at most `Hf`, and the workers hired are at most
  `Hw`. -/
  Feasible : Measure (ℝ≥0 × ℝ≥0 × ℝ≥0) → Prop
  /-- `IsEquilibrium w R`: `(w, R)` is an equilibrium. -/
  IsEquilibrium : (ℝ≥0 → ℝ≥0) → Measure (ℝ≥0 × ℝ≥0 × ℝ≥0) → Prop
  /-- `typeAllocation R`, the projection of `R` on `(x, y)`. -/
  typeAllocation : Measure (ℝ≥0 × ℝ≥0 × ℝ≥0) → Measure (ℝ≥0 × ℝ≥0)
  /-- `PositiveAssortative R`: matching is positive assortative. -/
  PositiveAssortative : Measure (ℝ≥0 × ℝ≥0 × ℝ≥0) → Prop
  /-- `NegativeAssortative R`: matching is negative assortative. -/
  NegativeAssortative : Measure (ℝ≥0 × ℝ≥0 × ℝ≥0) → Prop
  /-- `DifferentiallyAssortative R`: matching is differentially assortative. -/
  DifferentiallyAssortative : Measure (ℝ≥0 × ℝ≥0 × ℝ≥0) → Prop

/-- **Assignment economy with large firms.** Worker types $x$ and firm types $y$ in
$[0, \infty)$ are distributed according to finite Borel measures $H_w$ and $H_f$. Each firm owns
one unit of a resource, such as a manager's time, which it can spread over worker types. Output
is given by a function $F(x, y, l, r)$: a firm of type $y$ that puts resources $r$ on $l$ workers
of type $x$ produces $F(x, y, l, r)$. The function $F$ is twice continuously differentiable on
$(0, \infty)^4$, satisfies $F(x, y, c l, c r) = c\, F(x, y, l, r)$ for $c > 0$ on $[0, \infty)^4$
and $F_{33} < 0$ on $(0, \infty)^4$, and is positive on $(0, \infty)^4$. It is strictly increasing
and strictly concave in $l$ on $(0, \infty)$ when $x, y, r > 0$, and in $r$ when $x, y, l > 0$.
Also $F(x, y, l, 0) = 0$, and for $x, y, r > 0$, $F_3 \to \infty$ as $l \to 0^+$ and $F_3 \to 0$
as $l \to \infty$. Subscripts are partial derivatives in the order $(x, y, l, r)$, and only the
values of $F$ on $[0, \infty)^4$ enter. The economy comes with:

* the output per unit of resource at intensity $\theta$, $f(x, y, \theta) = F(x, y, \theta, 1)$,
  with $F(x, y, l, r) = r\, f(x, y, l / r)$ for $r > 0$;
* the firm's problem: given a wage schedule $w \colon [0, \infty) \to [0, \infty)$, a pair
  $(x, \theta)$ solves the problem of a firm of type $y$ when it maximizes
  $f(x', y, \theta') - \theta'\, w(x')$ over $x', \theta' \ge 0$;
* feasible allocations: a resource allocation is a Borel measure $\mathcal R$ on $[0, \infty)^3$,
  $\mathcal R(A \times B \times \Theta)$ being the resources that firms with types in $B$ put on
  workers with types in $A$ at intensities in $\Theta$; it is feasible when its marginal on firm
  types is at most $H_f$ and $\int_{A \times [0, \infty)^2} \theta\, d\mathcal R \le H_w(A)$ for
  every Borel set $A$ of worker types;
* equilibria: pairs $(w, \mathcal R)$ of a wage schedule and a feasible allocation such that every
  point $(x, y, \theta)$ of the support of $\mathcal R$ solves the problem of a firm of type $y$,
  and $\int_{I \times [0, \infty)^2} \theta\, d\mathcal R = H_w(I)$ on every interval $I$ of
  worker types with $w > 0$ at each of its points;
* the type allocation, the image of $\mathcal R$ under $(x, y, \theta) \mapsto (x, y)$;
* positive (negative) assortative matching: there is an $H_f$-null set $N$ of firm types such that
  any two points $(x, y)$ and $(x', y')$ of the support of the type allocation with
  $y, y' \notin N$ satisfy $(x' - x)(y' - y) \ge 0$ (respectively $\le 0$);
* differentially assortative matching: the support of $\mathcal R$ lies on a curve
  $\{(x, \mu(x), \theta(x))\}$ for functions $\mu$ and $\theta$ that are differentiable on
  $[0, \infty)$, with $\theta > 0$ and $\mu$ strictly monotone there.

Source: introduced here, for the assignment economy of J. Eeckhout and P. Kircher, *Assortative
matching with large firms*, Econometrica 86 (2018), pp. 88–92 (the agents, the output function
with constant returns and its assumptions, with the Inada conditions for $x, y, r > 0$ in
footnote 3 on p. 89, $f$ (2), the firm's problem (3), feasibility (4), Definition 1 and the
definitions of assortative matching), which is stated there with
$F \colon [0, \infty)^4 \to (0, \infty)$ twice differentiable and strictly concave in each
quantity in the interior, the type distributions and each firm's allocation described by
distribution functions, optimality required of each firm's whole allocation through (3) (the
problem per unit of resource is (6) in Lemma 1, p. 93), feasibility imposed on intervals of
worker types, market clearing on intervals where wages are positive almost everywhere, and
assortative matching defined through the supports of the firms' labor demands. Pages 88–92
state neither the condition $F_{33} < 0$ nor differentially assortative matching as defined
here; the simpler notion on p. 92 asks that almost every active firm type $y$ hire a single
worker type $\nu(y)$, with $\nu$ strictly monotone. -/
noncomputable def assignmentEconomy (E : LargeFirmEconomy) : AssignmentNotions E where
  f x y θ := E.F (x, y, θ, 1)
  F_eq x y l r hr := by
    have hr' : (0 : ℝ) < r := hr
    have h := E.homogeneous x y ((l / r : ℝ≥0) : ℝ) 1 x.2 y.2 (l / r).2 zero_le_one r hr'
    rw [mul_one, NNReal.coe_div, mul_div_cancel₀ _ hr'.ne'] at h
    exact h
  SolvesFirmProblem w y x θ :=
    ∀ x' θ' : ℝ≥0, E.F (x', y, θ', 1) - θ' * w x' ≤ E.F (x, y, θ, 1) - θ * w x
  Feasible R := R.map (fun p => p.2.1) ≤ E.Hf ∧
    ∀ A, MeasurableSet A → ∫⁻ p in A ×ˢ univ, (p.2.2 : ℝ≥0∞) ∂R ≤ E.Hw A
  IsEquilibrium w R :=
    (R.map (fun p => p.2.1) ≤ E.Hf ∧
      ∀ A, MeasurableSet A → ∫⁻ p in A ×ˢ univ, (p.2.2 : ℝ≥0∞) ∂R ≤ E.Hw A) ∧
    (∀ p ∈ R.support, ∀ x' θ' : ℝ≥0,
      E.F (x', p.2.1, θ', 1) - θ' * w x' ≤ E.F (p.1, p.2.1, p.2.2, 1) - p.2.2 * w p.1) ∧
    ∀ I : Set ℝ≥0, I.OrdConnected → (∀ x ∈ I, 0 < w x) →
      ∫⁻ p in I ×ˢ univ, (p.2.2 : ℝ≥0∞) ∂R = E.Hw I
  typeAllocation R := R.map fun p => (p.1, p.2.1)
  PositiveAssortative R := ∃ N : Set ℝ≥0, E.Hf N = 0 ∧
    ∀ p ∈ (R.map fun p => (p.1, p.2.1)).support, ∀ q ∈ (R.map fun p => (p.1, p.2.1)).support,
      p.2 ∉ N → q.2 ∉ N → 0 ≤ ((q.1 : ℝ) - p.1) * ((q.2 : ℝ) - p.2)
  NegativeAssortative R := ∃ N : Set ℝ≥0, E.Hf N = 0 ∧
    ∀ p ∈ (R.map fun p => (p.1, p.2.1)).support, ∀ q ∈ (R.map fun p => (p.1, p.2.1)).support,
      p.2 ∉ N → q.2 ∉ N → ((q.1 : ℝ) - p.1) * ((q.2 : ℝ) - p.2) ≤ 0
  DifferentiallyAssortative R := ∃ μ θ : ℝ → ℝ, DifferentiableOn ℝ μ (Ici 0) ∧
    DifferentiableOn ℝ θ (Ici 0) ∧ (∀ x, 0 ≤ x → 0 < θ x) ∧
    (StrictMonoOn μ (Ici 0) ∨ StrictAntiOn μ (Ici 0)) ∧
    ∀ p ∈ R.support, (p.2.1 : ℝ) = μ p.1 ∧ (p.2.2 : ℝ) = θ p.1

/-! ### Measures of firms and of workers hired -/

-- The workers hired under `R`, by worker type: the image of `θ • R` under `(x, y, θ) ↦ x`.
private noncomputable def hired (R : Measure (ℝ≥0 × ℝ≥0 × ℝ≥0)) : Measure ℝ≥0 :=
  (R.withDensity fun p => (p.2.2 : ℝ≥0∞)).map Prod.fst

private theorem hired_apply (R : Measure (ℝ≥0 × ℝ≥0 × ℝ≥0)) {A : Set ℝ≥0}
    (hA : MeasurableSet A) : hired R A = ∫⁻ p in A ×ˢ univ, (p.2.2 : ℝ≥0∞) ∂R := by
  rw [hired, Measure.map_apply measurable_fst hA, withDensity_apply _ (measurable_fst hA),
    prod_univ]

private theorem hired_le {R : Measure (ℝ≥0 × ℝ≥0 × ℝ≥0)} {μ : Measure ℝ≥0}
    (h : ∀ A, MeasurableSet A → ∫⁻ p in A ×ˢ univ, (p.2.2 : ℝ≥0∞) ∂R ≤ μ A) : hired R ≤ μ :=
  Measure.le_iff.2 fun A hA => (hired_apply R hA).trans_le (h A hA)

-- A measure `ν ≤ μ` that agrees with `μ` on the measurable subsets of `{h > 0}` gives the
-- positive part of `h` the same integral.
private theorem lintegral_ofReal_eq_of_le {ν μ : Measure ℝ≥0} (hle : ν ≤ μ) {h : ℝ≥0 → ℝ}
    (hh : AEMeasurable h μ) (heq : ∀ B, MeasurableSet B → B ⊆ {x | 0 < h x} → ν B = μ B) :
    ∫⁻ x, ENNReal.ofReal (h x) ∂ν = ∫⁻ x, ENNReal.ofReal (h x) ∂μ := by
  refine le_antisymm (lintegral_mono' hle le_rfl) ?_
  set g := hh.mk h
  have hgm : Measurable g := hh.measurable_mk
  have hhg : h =ᵐ[μ] g := hh.ae_eq_mk
  set T := (toMeasurable μ {x | h x ≠ g x})ᶜ with hT_def
  have hTm : MeasurableSet T := (measurableSet_toMeasurable _ _).compl
  have hTae : ∀ᵐ x ∂μ, x ∈ T := by
    rw [ae_iff]
    simp only [hT_def, mem_compl_iff, not_not, ofPred_mem_eq, measure_toMeasurable]
    exact hhg
  have hTeq : ∀ x ∈ T, h x = g x := fun x hx => by
    by_contra hne
    exact hx (subset_toMeasurable _ _ hne)
  set B := T ∩ {x | 0 < g x}
  have hBm : MeasurableSet B := hTm.inter (measurableSet_lt measurable_const hgm)
  have hBpos : B ⊆ {x | 0 < h x} := fun x hx => by
    have : 0 < g x := hx.2
    simpa [hTeq x hx.1] using this
  have hrestr : ν.restrict B = μ.restrict B := by
    ext t ht
    rw [Measure.restrict_apply ht, Measure.restrict_apply ht]
    exact heq _ (ht.inter hBm) (inter_subset_right.trans hBpos)
  have hνg : h =ᵐ[ν] g := hhg.filter_mono (ae_mono hle)
  have hzero : ∫⁻ x in Bᶜ, ENNReal.ofReal (g x) ∂μ = 0 := by
    rw [← lintegral_zero (μ := μ.restrict Bᶜ)]
    refine lintegral_congr_ae ?_
    rw [EventuallyEq, ae_restrict_iff' hBm.compl]
    filter_upwards [hTae] with x hxT hxB
    have : ¬ 0 < g x := fun hpos => hxB ⟨hxT, hpos⟩
    simp [ENNReal.ofReal_eq_zero.2 (not_lt.1 this)]
  calc ∫⁻ x, ENNReal.ofReal (h x) ∂μ = ∫⁻ x, ENNReal.ofReal (g x) ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hhg] with x hx
        rw [hx]
    _ = ∫⁻ x in B, ENNReal.ofReal (g x) ∂μ + ∫⁻ x in Bᶜ, ENNReal.ofReal (g x) ∂μ :=
        (lintegral_add_compl _ hBm).symm
    _ = ∫⁻ x in B, ENNReal.ofReal (g x) ∂ν := by rw [hzero, add_zero, hrestr]
    _ ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂ν := setLIntegral_le_lintegral _ _
    _ = ∫⁻ x, ENNReal.ofReal (h x) ∂ν := by
        refine lintegral_congr_ae ?_
        filter_upwards [hνg] with x hx
        rw [hx]

-- The profit of the firms, integrated over an allocation, is integrated over its firm marginal.
private theorem lintegral_firm {R : Measure (ℝ≥0 × ℝ≥0 × ℝ≥0)} {μ : Measure ℝ≥0}
    (hle : R.map (fun p => p.2.1) ≤ μ) {π : ℝ≥0 → ℝ} (hπ : AEMeasurable π μ) :
    ∫⁻ p, ENNReal.ofReal (π p.2.1) ∂R = ∫⁻ y, ENNReal.ofReal (π y) ∂(R.map fun p => p.2.1) :=
  (lintegral_map' (hπ.mono_measure hle).ennreal_ofReal measurable_snd.fst.aemeasurable).symm

-- The wage bill of an allocation is the wage integrated over the workers it hires.
private theorem lintegral_worker {R : Measure (ℝ≥0 × ℝ≥0 × ℝ≥0)} {μ : Measure ℝ≥0}
    (hle : hired R ≤ μ) {w : ℝ≥0 → ℝ≥0} (hw : AEMeasurable (fun x => (w x : ℝ)) μ) :
    ∫⁻ p, ENNReal.ofReal (p.2.2 * w p.1) ∂R = ∫⁻ x, ENNReal.ofReal (w x) ∂(hired R) := by
  have hθ : Measurable fun p : ℝ≥0 × ℝ≥0 × ℝ≥0 => (p.2.2 : ℝ≥0∞) :=
    measurable_snd.snd.coe_nnreal_ennreal
  have hw' : AEMeasurable (fun x => ENNReal.ofReal (w x)) (hired R) :=
    (hw.mono_measure hle).ennreal_ofReal
  have hw'' : AEMeasurable (fun p : ℝ≥0 × ℝ≥0 × ℝ≥0 => ENNReal.ofReal (w p.1))
      (R.withDensity fun p => (p.2.2 : ℝ≥0∞)) :=
    hw'.comp_measurable measurable_fst
  rw [hired, lintegral_map' hw' measurable_fst.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul₀' hθ.aemeasurable hw'']
  refine lintegral_congr fun p => ?_
  simp [Pi.mul_apply, ENNReal.ofReal_mul (NNReal.coe_nonneg _)]

-- Weighted by the intensity, the wage is almost everywhere measurable for an allocation whose
-- workers hired are at most `μ`.
private theorem aemeasurable_wage_bill {R : Measure (ℝ≥0 × ℝ≥0 × ℝ≥0)} {μ : Measure ℝ≥0}
    (hle : hired R ≤ μ) {w : ℝ≥0 → ℝ≥0} (hw : AEMeasurable (fun x => (w x : ℝ)) μ) :
    AEMeasurable (fun p : ℝ≥0 × ℝ≥0 × ℝ≥0 => (p.2.2 : ℝ) * w p.1) R := by
  have hw' := hw.mono_measure hle
  set g := hw'.mk _
  have hgm : Measurable g := hw'.measurable_mk
  have hwg := hw'.ae_eq_mk
  set N := toMeasurable (hired R) {x | (w x : ℝ) ≠ g x}
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : hired R N = 0 := by
    rw [measure_toMeasurable]
    exact hwg
  rw [hired_apply R hNm] at hN0
  have hθ : Measurable fun p : ℝ≥0 × ℝ≥0 × ℝ≥0 => (p.2.2 : ℝ≥0∞) :=
    measurable_snd.snd.coe_nnreal_ennreal
  have hθ0 : ∀ᵐ p ∂R, p ∈ N ×ˢ (univ : Set (ℝ≥0 × ℝ≥0)) → (p.2.2 : ℝ≥0∞) = 0 := by
    rw [← ae_restrict_iff' (hNm.prod MeasurableSet.univ)]
    exact (lintegral_eq_zero_iff hθ).1 hN0
  refine ⟨fun p => (p.2.2 : ℝ) * g p.1, measurable_snd.snd.coe_nnreal_real.mul
    (hgm.comp measurable_fst), ?_⟩
  filter_upwards [hθ0] with p hp
  by_cases hpN : p.1 ∈ N
  · have : (p.2.2 : ℝ≥0∞) = 0 := hp ⟨hpN, mem_univ _⟩
    simp [ENNReal.coe_eq_zero.1 this]
  · have : (w p.1 : ℝ) = g p.1 := by
      by_contra hne
      exact hpN (subset_toMeasurable _ _ hne)
    simp [this]

/-! ### Equilibrium allocations maximize total output -/

/-- **Equilibrium allocations maximize total output.** In the assignment economy with large
firms, let $(w, \mathcal R)$ be an equilibrium, and let
$\pi(y) = \sup_{x, \theta \ge 0} \bigl(f(x, y, \theta) - \theta\, w(x)\bigr)$ be the maximal
profit of a firm of type $y$. Assume that:

* for every $y$, the profits $f(x, y, \theta) - \theta\, w(x)$ with $x, \theta \ge 0$ are bounded
  above, that is, $\pi(y)$ is finite;
* $\pi \ge 0$, $\pi$ is $H_f$-integrable and $w$ is $H_w$-integrable;
* the marginal of $\mathcal R$ on firm types equals $H_f$ on every Borel subset of $\{\pi > 0\}$;
* $\int_{A \times [0, \infty)^2} \theta\, d\mathcal R = H_w(A)$ for every Borel set
  $A \subseteq \{w > 0\}$.

Then $f$ is $\mathcal R$-integrable, and every feasible allocation $\mathcal R'$ such that $f$ is
$\mathcal R'$-integrable has total output $\int f\, d\mathcal R' \le \int f\, d\mathcal R$.

Source: J. Eeckhout and P. Kircher, *Assortative matching with large firms*, Econometrica 86
(2018), p. 118, the proof of Proposition 1, Part I, with aggregate output (49), and p. 94, where
the authors appeal to the first welfare theorem, payoffs being linear in money, for an
equilibrium allocation giving at least the aggregate output of every feasible allocation. The
conditions on profits, wages and the use of resources, and the argument, are derived here. -/
theorem integral_le_integral_of_isEquilibrium (E : LargeFirmEconomy) {w : ℝ≥0 → ℝ≥0}
    {R : Measure (ℝ≥0 × ℝ≥0 × ℝ≥0)} (hR : (assignmentEconomy E).IsEquilibrium w R)
    {π : ℝ≥0 → ℝ}
    (hπ : ∀ y, π y = ⨆ q : ℝ≥0 × ℝ≥0, (assignmentEconomy E).f q.1 y q.2 - q.2 * w q.1)
    (hπ_bdd : ∀ y, BddAbove (range fun q : ℝ≥0 × ℝ≥0 =>
      (assignmentEconomy E).f q.1 y q.2 - q.2 * w q.1))
    (hπ_nonneg : ∀ y, 0 ≤ π y) (hπ_int : Integrable π E.Hf)
    (hw_int : Integrable (fun x => (w x : ℝ)) E.Hw)
    (hfirms : ∀ B, MeasurableSet B → B ⊆ {y | 0 < π y} → R.map (fun p => p.2.1) B = E.Hf B)
    (hworkers : ∀ A, MeasurableSet A → A ⊆ {x | 0 < w x} →
      ∫⁻ p in A ×ˢ univ, (p.2.2 : ℝ≥0∞) ∂R = E.Hw A) :
    Integrable (fun p => (assignmentEconomy E).f p.1 p.2.1 p.2.2) R ∧
      ∀ R' : Measure (ℝ≥0 × ℝ≥0 × ℝ≥0), (assignmentEconomy E).Feasible R' →
        Integrable (fun p => (assignmentEconomy E).f p.1 p.2.1 p.2.2) R' →
        ∫ p, (assignmentEconomy E).f p.1 p.2.1 p.2.2 ∂R' ≤
          ∫ p, (assignmentEconomy E).f p.1 p.2.1 p.2.2 ∂R := by
  set Φ : ℝ≥0 × ℝ≥0 × ℝ≥0 → ℝ := fun p => (assignmentEconomy E).f p.1 p.2.1 p.2.2 with hΦ
  set G : ℝ≥0 × ℝ≥0 × ℝ≥0 → ℝ := fun p => π p.2.1 + p.2.2 * w p.1 with hG
  -- profit maximization bounds output by profit plus wage bill, with equality on the support
  have hbound : ∀ p, Φ p ≤ G p := fun p => by
    have h := le_ciSup (hπ_bdd p.2.1) (p.1, p.2.2)
    rw [← hπ] at h
    simp only [hΦ, hG]
    linarith
  have hsupp : ∀ p ∈ R.support, Φ p = G p := fun p hp => by
    have h₁ : π p.2.1 ≤ (assignmentEconomy E).f p.1 p.2.1 p.2.2 - p.2.2 * w p.1 := by
      rw [hπ]
      exact ciSup_le fun q => hR.2.1 p hp q.1 q.2
    have h₂ := le_ciSup (hπ_bdd p.2.1) (p.1, p.2.2)
    rw [← hπ] at h₂
    simp only [hΦ, hG]
    linarith
  have hae : Φ =ᵐ[R] G := by
    filter_upwards [Measure.support_mem_ae (μ := R)] with p hp using hsupp p hp
  have hπm : AEMeasurable π E.Hf := hπ_int.aemeasurable
  have hwm : AEMeasurable (fun x => (w x : ℝ)) E.Hw := hw_int.aemeasurable
  set Bd := ∫⁻ y, ENNReal.ofReal (π y) ∂E.Hf + ∫⁻ x, ENNReal.ofReal (w x) ∂E.Hw with hBd_def
  have hBd : Bd ≠ ∞ :=
    (ENNReal.add_lt_top.2 ⟨Integrable.lintegral_lt_top hπ_int,
      Integrable.lintegral_lt_top hw_int⟩).ne
  -- the profit and wage parts of an allocation
  have hsplit : ∀ R'' : Measure (ℝ≥0 × ℝ≥0 × ℝ≥0), (assignmentEconomy E).Feasible R'' →
      ∫⁻ p, (ENNReal.ofReal (π p.2.1) + ENNReal.ofReal (p.2.2 * w p.1)) ∂R'' =
        ∫⁻ y, ENNReal.ofReal (π y) ∂(R''.map fun p => p.2.1) +
          ∫⁻ x, ENNReal.ofReal (w x) ∂(hired R'') := fun R'' hF => by
    have hπR : AEMeasurable (fun p : ℝ≥0 × ℝ≥0 × ℝ≥0 => ENNReal.ofReal (π p.2.1)) R'' :=
      ((hπm.mono_measure hF.1).comp_measurable measurable_snd.fst).ennreal_ofReal
    rw [lintegral_add_left' hπR, lintegral_firm hF.1 hπm, lintegral_worker (hired_le hF.2) hwm]
  have hle : ∀ R'' : Measure (ℝ≥0 × ℝ≥0 × ℝ≥0), (assignmentEconomy E).Feasible R'' →
      ∫⁻ p, ENNReal.ofReal (G p) ∂R'' ≤ Bd := fun R'' hF => by
    calc ∫⁻ p, ENNReal.ofReal (G p) ∂R''
        ≤ ∫⁻ p, (ENNReal.ofReal (π p.2.1) + ENNReal.ofReal (p.2.2 * w p.1)) ∂R'' :=
          lintegral_mono fun p => ENNReal.ofReal_add_le
      _ ≤ Bd := by
          rw [hsplit R'' hF]
          exact add_le_add (lintegral_mono' hF.1 le_rfl) (lintegral_mono' (hired_le hF.2) le_rfl)
  have hFR : (assignmentEconomy E).Feasible R := hR.1
  have heqR : ∫⁻ p, ENNReal.ofReal (G p) ∂R = Bd := by
    have hw_eq : ∀ B, MeasurableSet B → B ⊆ {x | 0 < (w x : ℝ)} → hired R B = E.Hw B :=
      fun B hB hBpos => by
        rw [hired_apply R hB]
        exact hworkers B hB fun x hx => NNReal.coe_pos.1 (hBpos hx)
    calc ∫⁻ p, ENNReal.ofReal (G p) ∂R
        = ∫⁻ p, (ENNReal.ofReal (π p.2.1) + ENNReal.ofReal (p.2.2 * w p.1)) ∂R :=
          lintegral_congr fun p => ENNReal.ofReal_add (hπ_nonneg _) (by positivity)
      _ = Bd := by
          rw [hsplit R hFR, lintegral_ofReal_eq_of_le hFR.1 hπm hfirms,
            lintegral_ofReal_eq_of_le (hired_le hFR.2) hwm hw_eq]
  have hGnn : ∀ p, 0 ≤ G p := fun p => add_nonneg (hπ_nonneg _) (by positivity)
  have hGm : AEMeasurable G R :=
    ((hπm.mono_measure hFR.1).comp_measurable measurable_snd.fst).add
      (aemeasurable_wage_bill (hired_le hFR.2) hwm)
  have hGint : Integrable G R := by
    refine ⟨hGm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hGnn), heqR]
    exact hBd.lt_top
  have hΦR : ∫ p, Φ p ∂R = Bd.toReal := by
    rw [integral_congr_ae hae, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hGnn)
      hGm.aestronglyMeasurable, heqR]
  refine ⟨hGint.congr hae.symm, fun R' hR' hΦ' => ?_⟩
  rw [hΦR]
  calc ∫ p, Φ p ∂R' ≤ (∫⁻ p, ENNReal.ofReal (Φ p) ∂R').toReal := by
        rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hΦ']
        exact sub_le_self _ ENNReal.toReal_nonneg
    _ ≤ Bd.toReal := ENNReal.toReal_mono hBd
        ((lintegral_mono fun p => ENNReal.ofReal_le_ofReal (hbound p)).trans (hle R' hR'))

end Domains.Economics.LargeFirmSorting

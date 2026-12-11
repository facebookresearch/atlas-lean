/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Preference.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Support
import Domains.Economics.Risk.FiniteLotteryCriteria
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact

/-!
# Matching choices make random self-control more temptation averse

Let `Z` be a finite set of prizes. A lottery is a probability vector in the standard simplex
`Δ(Z) ⊆ ℝ^Z`, the weights of an element of Mathlib's `StdSimplex ℝ Z`; an expected-utility (EU)
function is identified with its payoff vector `w ∈ ℝ^Z`, with value `w(α) = w ⬝ᵥ α`
(`dotProduct`) at a lottery `α`, and a menu is a nonempty compact set of lotteries. The best
elements `B_w(x)` of a menu `x` for `w` are the choice from `x` of the relation `w(α) ≤ w(β)`
(`MathlibExt.Economics.PreferenceRelation.choice`). A random Strotz representation `(u, μ)` values
a menu `x` by `V_RS(x) = ∫ max_{β ∈ B_w(x)} u(β) μ(dw)`, and a random GP (Gul–Pesendorfer)
representation `(û, ν)` values it by
`V_RGP(x) = ∫ [max_{α ∈ x} (û(α) + v(α)) - max_{α ∈ x} v(α)] ν(dv)`. Their selection functions
describe choices from menus. Dekel and Lipman show that if one random choice function is generated
by selection functions of both, and `û` is a positive affine transformation of `u`, then the
random GP preference over menus is more temptation averse than the random Strotz preference.

## Main results

* `isMoreTemptationAverse_of_generates`: the comparison.

## Implementation notes

Both values are Bochner integrals of real functions, and the maxima are suprema of sets of
values (`sSup`). A selection function is a map from menus and EU functions to vectors, measurable
in the EU function for each menu, whose values matter on the support of the measure; a random
choice function assigns a measure on `ℝ^Z` to each menu, and only its values on measurable subsets
of the menu are constrained.

Under the theorem's hypotheses, let $P_x$ be the common law of the two selections from menu $x$.
Then $V_{RS}(x)=\int u\,dP_x$ and $V_{RGP}(x)\le\int \hat u\,dP_x$.
The measure $P_x$ agrees with $\rho_x$ on the menu; $\rho_x$ may have additional mass outside it.

On a lottery, `û = a u + c` gives `û(α) = a u(α) + c` by
`MathlibExt.Economics.Risk.expectedUtility_comp_affine`.

Public helpers: `IsMenu`, `randomStrotzValue`, `randomGPValue`, `IsStrotzSelection`,
`IsGPSelection`, `Generates`, `IsMoreTemptationAverse`, `abs_dotProduct_le`, `dotProduct_of_affine`,
`choice_singleton`, `randomStrotzValue_singleton`, `randomGPValue_singleton`,
`randomStrotzValue_eq`, `randomGPValue_le` and `map_eq_map_of_generates`.

## References

* E. Dekel and B. L. Lipman, *Costly self-control and random self-indulgence*, Econometrica 80
  (2012), 1271–1302.
-/

@[expose] public section

namespace Domains.Economics.Temptation

open MeasureTheory Set Matrix Convexity MathlibExt.Economics

variable {Z : Type*} [Fintype Z]

/-! ### Menus and the two values -/

-- A menu: a nonempty compact set of lotteries, the weight vectors of `StdSimplex ℝ Z`.
@[nolint docBlame]
def IsMenu (x : Set (Z → ℝ)) : Prop :=
  x.Nonempty ∧ IsCompact x ∧ x ⊆ range (fun t : StdSimplex ℝ Z => ⇑t.weights)

-- The random Strotz value `V_RS(x) = ∫ max_{β ∈ B_w(x)} u(β) μ(dw)` of a menu `x`, where
-- `B_w(x)` is the choice from `x` of the relation `w ⬝ᵥ α ≤ w ⬝ᵥ β`.
@[nolint docBlame]
noncomputable def randomStrotzValue (u : Z → ℝ) (μ : Measure (Z → ℝ)) (x : Set (Z → ℝ)) : ℝ :=
  ∫ w, sSup ((u ⬝ᵥ ·) '' PreferenceRelation.choice (fun b a => w ⬝ᵥ a ≤ w ⬝ᵥ b) x) ∂μ

-- The random GP value `V_RGP(x) = ∫ [max_{α ∈ x} (u(α) + v(α)) - max_{α ∈ x} v(α)] ν(dv)`.
@[nolint docBlame]
noncomputable def randomGPValue (u : Z → ℝ) (ν : Measure (Z → ℝ)) (x : Set (Z → ℝ)) : ℝ :=
  ∫ v, (sSup ((fun α => u ⬝ᵥ α + v ⬝ᵥ α) '' x) - sSup ((v ⬝ᵥ ·) '' x)) ∂ν

-- A selection function for the random Strotz representation `(u, μ)`: for every menu `x`, a
-- measurable map `w ↦ β*(x, w)` with `β*(x, w) ∈ B_u(B_w(x))` for every `w` in the support of `μ`.
@[nolint docBlame]
def IsStrotzSelection (u : Z → ℝ) (μ : Measure (Z → ℝ))
    (β : Set (Z → ℝ) → (Z → ℝ) → Z → ℝ) : Prop :=
  ∀ x, IsMenu x → Measurable (β x) ∧ ∀ w ∈ μ.support,
    β x w ∈ PreferenceRelation.choice (fun b a => u ⬝ᵥ a ≤ u ⬝ᵥ b)
      (PreferenceRelation.choice (fun b a => w ⬝ᵥ a ≤ w ⬝ᵥ b) x)

-- A selection function for the random GP representation `(u, ν)`: for every menu `x`, a measurable
-- map `v ↦ β̂*(x, v)` with `β̂*(x, v) ∈ B_{u+v}(x)` for every `v` in the support of `ν`.
@[nolint docBlame]
def IsGPSelection (u : Z → ℝ) (ν : Measure (Z → ℝ))
    (β : Set (Z → ℝ) → (Z → ℝ) → Z → ℝ) : Prop :=
  ∀ x, IsMenu x → Measurable (β x) ∧ ∀ v ∈ ν.support,
    β x v ∈ PreferenceRelation.choice (fun b a => (u + v) ⬝ᵥ a ≤ (u + v) ⬝ᵥ b) x

-- The random choice function `ρ` is generated by the selection function `β` for the measure `μ`:
-- `ρ_x(E) = μ({w | β(x, w) ∈ E})` for every menu `x` and every measurable `E ⊆ x`.
@[nolint docBlame]
def Generates (μ : Measure (Z → ℝ)) (β : Set (Z → ℝ) → (Z → ℝ) → Z → ℝ)
    (ρ : Set (Z → ℝ) → Measure (Z → ℝ)) : Prop :=
  ∀ x, IsMenu x → ∀ E, MeasurableSet E → E ⊆ x → ρ x E = μ {w | β x w ∈ E}

-- The weak preference `pref₂` on menus (`pref x y` meaning `x ⪰ y`) is more temptation averse than
-- `pref₁`: the two agree on the menus of one lottery, and for every menu `x` and `α ∈ x`,
-- `{α} ≻₁ x` implies `{α} ≻₂ x`.
@[nolint docBlame]
def IsMoreTemptationAverse (pref₁ pref₂ : Set (Z → ℝ) → Set (Z → ℝ) → Prop) : Prop :=
  (∀ s t : StdSimplex ℝ Z, pref₁ {⇑s.weights} {⇑t.weights} ↔ pref₂ {⇑s.weights} {⇑t.weights}) ∧
    ∀ x, IsMenu x → ∀ α ∈ x, pref₁ {α} x ∧ ¬ pref₁ x {α} → pref₂ {α} x ∧ ¬ pref₂ x {α}

/-! ### Expected utility -/

private theorem continuous_dotProduct_left (w : Z → ℝ) : Continuous (w ⬝ᵥ ·) :=
  continuous_const.dotProduct continuous_id

-- On lotteries, the value is bounded by `∑ z, |w z|`.
theorem abs_dotProduct_le (w : Z → ℝ) {α : Z → ℝ}
    (hα : α ∈ range (fun t : StdSimplex ℝ Z => ⇑t.weights)) : |w ⬝ᵥ α| ≤ ∑ z, |w z| := by
  obtain ⟨t, rfl⟩ := hα
  unfold dotProduct
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
  have h1 : t.weights z ≤ 1 :=
    t.total_of_fintype ▸ Finset.single_le_sum (fun i _ => t.weights_nonneg i) (Finset.mem_univ z)
  rw [abs_mul, abs_of_nonneg (t.weights_nonneg z)]
  exact mul_le_of_le_one_right (abs_nonneg _) h1

-- On lotteries, `û = a u + c` coordinatewise gives `û(α) = a u(α) + c`.
theorem dotProduct_of_affine {u û : Z → ℝ} {a c : ℝ} (hû : ∀ z, û z = a * u z + c) {α : Z → ℝ}
    (hα : α ∈ range (fun t : StdSimplex ℝ Z => ⇑t.weights)) : û ⬝ᵥ α = a * (u ⬝ᵥ α) + c := by
  obtain ⟨t, rfl⟩ := hα
  have h : ∀ v : Z → ℝ, v ⬝ᵥ ⇑t.weights = ExpectedUtility.expectedUtility v t := fun v => by
    simp only [dotProduct, ExpectedUtility.expectedUtility, mul_comm]
  rw [h, h, show û = (fun w => a * w + c) ∘ u from funext hû]
  exact Risk.expectedUtility_comp_affine a c t u

omit [Fintype Z] in
private theorem sSup_image_eq {f : (Z → ℝ) → ℝ} {s : Set (Z → ℝ)} {b : Z → ℝ} (hb : b ∈ s)
    (h : ∀ a ∈ s, f a ≤ f b) : sSup (f '' s) = f b :=
  IsGreatest.csSup_eq ⟨mem_image_of_mem f hb, by rintro _ ⟨a, ha, rfl⟩; exact h a ha⟩

omit [Fintype Z] in
private theorem exists_eq_sSup_image {x : Set (Z → ℝ)} (hx : IsMenu x) {f : (Z → ℝ) → ℝ}
    (hf : Continuous f) : ∃ b ∈ x, sSup (f '' x) = f b ∧ ∀ a ∈ x, f a ≤ f b := by
  obtain ⟨b, hb, hmax⟩ := hx.2.1.exists_isMaxOn hx.1 hf.continuousOn
  exact ⟨b, hb, sSup_image_eq hb fun a ha => hmax ha, fun a ha => hmax ha⟩

/-! ### Singleton menus -/

-- The only best element of a singleton menu is its lottery.
theorem choice_singleton (w α : Z → ℝ) :
    PreferenceRelation.choice (fun b a => w ⬝ᵥ a ≤ w ⬝ᵥ b) {α} = {α} := by
  ext β
  constructor
  · exact fun h => h.1
  · intro h
    rw [mem_singleton_iff] at h
    subst h
    exact ⟨mem_singleton _, fun a ha => by rw [mem_singleton_iff.1 ha]⟩

-- The random Strotz value of a singleton menu `{α}` is `u(α)`.
theorem randomStrotzValue_singleton (u : Z → ℝ) (μ : Measure (Z → ℝ)) [IsProbabilityMeasure μ]
    (α : Z → ℝ) : randomStrotzValue u μ {α} = u ⬝ᵥ α := by
  simp [randomStrotzValue, choice_singleton]

-- The random GP value of a singleton menu `{α}` is `u(α)`.
theorem randomGPValue_singleton (u : Z → ℝ) (ν : Measure (Z → ℝ)) [IsProbabilityMeasure ν]
    (α : Z → ℝ) : randomGPValue u ν {α} = u ⬝ᵥ α := by
  simp [randomGPValue]

/-! ### The two values and the selection functions -/

-- The random Strotz value of a menu is the integral of `u(β*(x, w))`.
theorem randomStrotzValue_eq {u : Z → ℝ} {μ : Measure (Z → ℝ)}
    {β : Set (Z → ℝ) → (Z → ℝ) → Z → ℝ} (hβ : IsStrotzSelection u μ β) {x : Set (Z → ℝ)}
    (hx : IsMenu x) : randomStrotzValue u μ x = ∫ w, u ⬝ᵥ β x w ∂μ := by
  refine integral_congr_ae ?_
  filter_upwards [Measure.support_mem_ae (μ := μ)] with w hw
  obtain ⟨hbx, hmax⟩ := (hβ x hx).2 w hw
  exact sSup_image_eq hbx hmax

-- The random GP value of a menu is at most the integral of `u(β̂*(x, v))`.
theorem randomGPValue_le {u : Z → ℝ} {ν : Measure (Z → ℝ)} [IsFiniteMeasure ν]
    {β : Set (Z → ℝ) → (Z → ℝ) → Z → ℝ} (hβ : IsGPSelection u ν β) {x : Set (Z → ℝ)}
    (hx : IsMenu x) : randomGPValue u ν x ≤ ∫ v, u ⬝ᵥ β x v ∂ν := by
  obtain ⟨hmeas, hsel⟩ := hβ x hx
  have hcont : Continuous fun v : Z → ℝ =>
      sSup ((fun α => u ⬝ᵥ α + v ⬝ᵥ α) '' x) - sSup ((v ⬝ᵥ ·) '' x) := by
    refine Continuous.sub ?_ ?_
    · exact hx.2.1.continuous_sSup (f := fun v α => u ⬝ᵥ α + v ⬝ᵥ α)
        ((continuous_const.dotProduct continuous_snd).add
          (continuous_fst.dotProduct continuous_snd))
    · exact hx.2.1.continuous_sSup (f := fun v α => v ⬝ᵥ α)
        (continuous_fst.dotProduct continuous_snd)
  -- The integrand is bounded by `∑ z, |u z|`.
  have hbound : ∀ v : Z → ℝ,
      ‖sSup ((fun α => u ⬝ᵥ α + v ⬝ᵥ α) '' x) - sSup ((v ⬝ᵥ ·) '' x)‖ ≤ ∑ z, |u z| := by
    intro v
    obtain ⟨b₁, hb₁, h₁, hmax₁⟩ := exists_eq_sSup_image hx (f := fun α => u ⬝ᵥ α + v ⬝ᵥ α)
      ((continuous_dotProduct_left u).add (continuous_dotProduct_left v))
    obtain ⟨b₂, hb₂, h₂, hmax₂⟩ := exists_eq_sSup_image hx (continuous_dotProduct_left v)
    rw [h₁, h₂, Real.norm_eq_abs, abs_le]
    have hu₁ := abs_le.1 (abs_dotProduct_le u (hx.2.2 hb₁))
    have hu₂ := abs_le.1 (abs_dotProduct_le u (hx.2.2 hb₂))
    have hv := hmax₂ b₁ hb₁
    have huv := hmax₁ b₂ hb₂
    constructor <;> linarith
  have hgmeas : Measurable fun v => u ⬝ᵥ β x v :=
    (continuous_dotProduct_left u).measurable.comp hmeas
  have hgbound : ∀ᵐ v ∂ν, ‖u ⬝ᵥ β x v‖ ≤ ∑ z, |u z| := by
    filter_upwards [Measure.support_mem_ae (μ := ν)] with v hv
    exact abs_dotProduct_le u (hx.2.2 (hsel v hv).1)
  refine integral_mono_ae (Integrable.of_bound hcont.aestronglyMeasurable _ (ae_of_all _ hbound))
    (Integrable.of_bound hgmeas.aestronglyMeasurable _ hgbound) ?_
  filter_upwards [Measure.support_mem_ae (μ := ν)] with v hv
  obtain ⟨hbx, hmax⟩ := hsel v hv
  have h1 : sSup ((fun α => u ⬝ᵥ α + v ⬝ᵥ α) '' x) = u ⬝ᵥ β x v + v ⬝ᵥ β x v :=
    sSup_image_eq hbx fun a ha => by simpa only [add_dotProduct] using hmax a ha
  have h2 : v ⬝ᵥ β x v ≤ sSup ((v ⬝ᵥ ·) '' x) :=
    le_csSup ((hx.2.1.image (continuous_dotProduct_left v)).bddAbove) (mem_image_of_mem _ hbx)
  rw [h1]
  linarith

-- If one random choice function is generated by a selection function for `(u, μ)` and by one for
-- `(û, ν)`, the two selection functions push `μ` and `ν` forward to the same measure at every menu.
theorem map_eq_map_of_generates {u û : Z → ℝ} {μ ν : Measure (Z → ℝ)}
    {βs βh : Set (Z → ℝ) → (Z → ℝ) → Z → ℝ} {ρ : Set (Z → ℝ) → Measure (Z → ℝ)}
    (hβs : IsStrotzSelection u μ βs) (hρs : Generates μ βs ρ) (hβh : IsGPSelection û ν βh)
    (hρh : Generates ν βh ρ) {x : Set (Z → ℝ)} (hx : IsMenu x) :
    μ.map (βs x) = ν.map (βh x) := by
  have hxm : MeasurableSet x := hx.2.1.isClosed.measurableSet
  ext E hE
  rw [Measure.map_apply (hβs x hx).1 hE, Measure.map_apply (hβh x hx).1 hE]
  have hs : μ (βs x ⁻¹' E) = μ {w | βs x w ∈ E ∩ x} := by
    refine measure_congr ?_
    filter_upwards [Measure.support_mem_ae (μ := μ)] with w hw
    have hmem : βs x w ∈ x := ((hβs x hx).2 w hw).1.1
    exact ⟨fun h => (⟨h, hmem⟩ : βs x w ∈ E ∩ x), fun h => (h : βs x w ∈ E ∩ x).1⟩
  have hh : ν (βh x ⁻¹' E) = ν {v | βh x v ∈ E ∩ x} := by
    refine measure_congr ?_
    filter_upwards [Measure.support_mem_ae (μ := ν)] with v hv
    have hmem : βh x v ∈ x := ((hβh x hx).2 v hv).1
    exact ⟨fun h => (⟨h, hmem⟩ : βh x v ∈ E ∩ x), fun h => (h : βh x v ∈ E ∩ x).1⟩
  rw [hs, hh, ← hρs x hx _ (hE.inter hxm) inter_subset_right,
    ← hρh x hx _ (hE.inter hxm) inter_subset_right]

/-! ### The comparison -/

/-- **Matching choices from menus make the random self-control preference more temptation
averse.** Let $Z$ be a finite set of prizes. Identify a lottery with its probability vector in the
standard simplex $\Delta(Z) \subseteq \mathbb{R}^Z$ and an expected-utility function $w$ with its
payoff vector in $\mathbb{R}^Z$ (with the Borel σ-algebra), so that
$w(\alpha) = \sum_{z \in Z} w_z \alpha_z$; a menu is a nonempty compact subset of $\Delta(Z)$, and
$B_w(x) = \{\beta \in x : w(\beta) \ge w(\alpha) \text{ for all } \alpha \in x\}$. Let
$u, \hat u \in \mathbb{R}^Z$ with $\hat u = a u + c \mathbf{1}$ for some reals $a > 0$ and $c$,
let $\mu$ and $\nu$ be probability measures on $\mathbb{R}^Z$, and let

$$V_{RS}(x) = \int \max_{\beta \in B_w(x)} u(\beta)\, \mu(dw), \qquad
V_{RGP}(x) = \int \Bigl[\max_{\alpha \in x} \bigl(\hat u(\alpha) + v(\alpha)\bigr)
  - \max_{\alpha \in x} v(\alpha)\Bigr] \nu(dv)$$

(`randomStrotzValue`, `randomGPValue`, each maximum taken as the supremum of the values), with
$\succsim_{RS}$ and $\succsim_{RGP}$ the preferences on menus that they represent:
$x \succsim y$ when $V(x) \ge V(y)$. Suppose that a random choice function $\rho$, a measure
$\rho_x$ for each menu $x$, is generated both by a selection function $\beta^*$ for $(u, \mu)$ and
by a selection function $\hat\beta^*$ for $(\hat u, \nu)$: for every menu $x$, the maps
$w \mapsto \beta^*(x, w)$ and $v \mapsto \hat\beta^*(x, v)$ are measurable,
$\beta^*(x, w) \in B_u(B_w(x))$ for every $w$ in the support of $\mu$,
$\hat\beta^*(x, v) \in B_{\hat u + v}(x)$ for every $v$ in the support of $\nu$, and
$\rho_x(E) = \mu(\{w : \beta^*(x, w) \in E\}) = \nu(\{v : \hat\beta^*(x, v) \in E\})$ for every
measurable $E \subseteq x$. Then $\succsim_{RGP}$ is more temptation averse than $\succsim_{RS}$:
the two agree on singleton menus, and for every menu $x$ and every $\alpha \in x$,
$\{\alpha\} \succ_{RS} x$ implies $\{\alpha\} \succ_{RGP} x$.

Source: E. Dekel and B. L. Lipman, "Costly self-control and random self-indulgence",
*Econometrica* 80 (2012), 1271–1302, Section 5, Theorem 5 (p. 1286), without its strictness
clause, stated there for $\hat u$ representing the same preference over singleton menus as $u$,
nontrivial $u$, $\hat u$, $\mu$ and $\nu$, and selection functions measurable on the product of
the menus and the support; here $\hat u = a u + c \mathbf{1}$ with $a > 0$, no nontriviality is
assumed, and a selection function need only be measurable in the EU function for each menu. -/
theorem isMoreTemptationAverse_of_generates {μ ν : Measure (Z → ℝ)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {u û : Z → ℝ} {a c : ℝ} (ha : 0 < a)
    (hû : ∀ z, û z = a * u z + c) {βs βh : Set (Z → ℝ) → (Z → ℝ) → Z → ℝ}
    {ρ : Set (Z → ℝ) → Measure (Z → ℝ)} (hβs : IsStrotzSelection u μ βs)
    (hρs : Generates μ βs ρ) (hβh : IsGPSelection û ν βh) (hρh : Generates ν βh ρ) :
    IsMoreTemptationAverse (fun x y => randomStrotzValue u μ y ≤ randomStrotzValue u μ x)
      (fun x y => randomGPValue û ν y ≤ randomGPValue û ν x) := by
  refine ⟨fun s t => ?_, fun x hx α hα => ?_⟩
  · simp only [randomStrotzValue_singleton, randomGPValue_singleton,
      dotProduct_of_affine hû (mem_range_self s), dotProduct_of_affine hû (mem_range_self t)]
    constructor
    · intro h
      nlinarith
    · intro h
      exact le_of_mul_le_mul_left (by linarith) ha
  · rintro ⟨-, hlt⟩
    dsimp only at hlt ⊢
    rw [randomStrotzValue_singleton] at hlt
    rw [randomGPValue_singleton, dotProduct_of_affine hû (hx.2.2 hα)]
    -- The random GP value of `x` is at most `a V_RS(x) + c`.
    have hS := randomStrotzValue_eq hβs hx
    have hint : Integrable (fun w => u ⬝ᵥ βs x w) μ := by
      refine Integrable.of_bound ((continuous_dotProduct_left u).measurable.comp
        (hβs x hx).1).aestronglyMeasurable (∑ z, |u z|) ?_
      filter_upwards [Measure.support_mem_ae (μ := μ)] with w hw
      exact abs_dotProduct_le u (hx.2.2 ((hβs x hx).2 w hw).1.1)
    have hGP : randomGPValue û ν x ≤ a * randomStrotzValue u μ x + c := by
      refine (randomGPValue_le hβh hx).trans (le_of_eq ?_)
      rw [← integral_map (hβh x hx).1.aemeasurable
          (continuous_dotProduct_left û).aestronglyMeasurable,
        ← map_eq_map_of_generates hβs hρs hβh hρh hx,
        integral_map (hβs x hx).1.aemeasurable
          (continuous_dotProduct_left û).aestronglyMeasurable, hS]
      have hae : (fun w => û ⬝ᵥ βs x w) =ᵐ[μ] fun w => a * (u ⬝ᵥ βs x w) + c := by
        filter_upwards [Measure.support_mem_ae (μ := μ)] with w hw
        exact dotProduct_of_affine hû (hx.2.2 ((hβs x hx).2 w hw).1.1)
      rw [integral_congr_ae hae, integral_add (hint.const_mul a) (integrable_const c),
        integral_const_mul]
      simp
    have hlt' : randomStrotzValue u μ x < u ⬝ᵥ α := lt_of_not_ge hlt
    have hfin : randomGPValue û ν x < a * (u ⬝ᵥ α) + c := by nlinarith
    exact ⟨hfin.le, not_le.2 hfin⟩

end Domains.Economics.Temptation

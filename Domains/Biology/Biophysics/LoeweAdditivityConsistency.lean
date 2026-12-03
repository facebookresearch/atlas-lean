/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.Pharmacodynamics
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue

/-!
# The Loewe additivity consistency condition

For two dose–response curves `f₁, f₂` on doses `x ≥ 0`, the response-equivalent dose
`x₁^equiv(x₂) = f₁⁻¹ (f₂ x₂)` replaces a dose of compound 2 by the dose of compound 1 with the
same response. Adding it to a dose of compound 1, or the other way round, gives the two explicit
Loewe null response surfaces `f₂→₁` and `f₁→₂`, and the Loewe additivity consistency condition
(LACC) asks that they agree.

For continuous, strictly monotone curves with the same response at zero dose and the same limit
at infinite dose, the LACC holds if and only if a dose and its equivalent are proportional,
`x₁^equiv(x₂) = c * x₂`: the curves are horizontal shifts of each other on the log-dose axis.
Then the general isobole equation defines the same surface and its isoboles are parallel line
segments. For Hill curves this means equal baseline, maximal effect and slope.

The proof applies `f₁⁻¹` to the consistency condition: it makes `g = f₁⁻¹ ∘ f₂` additive on
`[0, ∞)`, and a nonnegative additive function there is linear.

## References

* S. Lederer, T. M. H. Dijkstra and T. Heskes, "Additive dose response models: explicit
  formulation and the Loewe additivity consistency condition", Front. Pharmacol. 9 (2018), 31,
  Sections 2.1.1 and 2.2, Eqs. (1)–(11), Theorem 1 and Corollary 1.
-/

@[expose] public section

open Filter Set Topology MathlibExt.Biology.Biophysics.Pharmacodynamics

namespace Domains.Biology.Biophysics.LoeweAdditivityConsistency

/-- **Loewe response-equivalent dose.** For dose–response curves `f g : ℝ → ℝ` and a dose `x`,
`equivDose f g x = f⁻¹ (g x)` is the dose of the compound with curve `f` that gives the response
of dose `x` of the compound with curve `g`. Here `f⁻¹` is `Function.invFunOn f (Set.Ici 0)`: at a
response `y` it is a chosen dose `d ≥ 0` with `f d = y` when one exists, and an unspecified real
number otherwise. In the source's notation, `x₁^equiv(x₂)` is `equivDose f₁ f₂ x₂` and
`x₂^equiv(x₁)` is `equivDose f₂ f₁ x₁`.

Source: S. Lederer, T. M. H. Dijkstra and T. Heskes, Front. Pharmacol. 9 (2018), 31,
Section 2.2.1, Eqs. (4) and (5). -/
noncomputable def equivDose (f g : ℝ → ℝ) (x : ℝ) : ℝ :=
  Function.invFunOn f (Ici 0) (g x)

/-- **Loewe null response surface exchanging compound 2 for compound 1.** For dose–response
curves `f₁ f₂ : ℝ → ℝ` and doses `x₁, x₂`, it is `f₁ (x₁ + equivDose f₁ f₂ x₂)`: dose `x₂` of
compound 2 is replaced by its response-equivalent dose of compound 1, and the response of
compound 1 is taken at the total dose. This is the source's `f₂→₁(x₁, x₂)`.

Source: S. Lederer, T. M. H. Dijkstra and T. Heskes, Front. Pharmacol. 9 (2018), 31,
Section 2.2.1, Eq. (6). -/
noncomputable def surfaceTwoToOne (f₁ f₂ : ℝ → ℝ) (x₁ x₂ : ℝ) : ℝ :=
  f₁ (x₁ + equivDose f₁ f₂ x₂)

/-- **Loewe null response surface exchanging compound 1 for compound 2.** For dose–response
curves `f₁ f₂ : ℝ → ℝ` and doses `x₁, x₂`, it is `f₂ (equivDose f₂ f₁ x₁ + x₂)`: dose `x₁` of
compound 1 is replaced by its response-equivalent dose of compound 2, and the response of
compound 2 is taken at the total dose. This is the source's `f₁→₂(x₁, x₂)`.

Source: S. Lederer, T. M. H. Dijkstra and T. Heskes, Front. Pharmacol. 9 (2018), 31,
Section 2.2.1, Eq. (7). -/
noncomputable def surfaceOneToTwo (f₁ f₂ : ℝ → ℝ) (x₁ x₂ : ℝ) : ℝ :=
  f₂ (equivDose f₂ f₁ x₁ + x₂)

/-- **Loewe additivity consistency condition for two dose–response curves.** Curves
`f₁ f₂ : ℝ → ℝ` satisfy it when the two Loewe null response surfaces agree at all doses
`x₁, x₂ ≥ 0`: `surfaceTwoToOne f₁ f₂ x₁ x₂ = surfaceOneToTwo f₁ f₂ x₁ x₂`.

Source: S. Lederer, T. M. H. Dijkstra and T. Heskes, Front. Pharmacol. 9 (2018), 31,
Section 2.2.1, Eq. (8). -/
def LoeweConsistent (f₁ f₂ : ℝ → ℝ) : Prop :=
  ∀ x₁ x₂ : ℝ, 0 ≤ x₁ → 0 ≤ x₂ → surfaceTwoToOne f₁ f₂ x₁ x₂ = surfaceOneToTwo f₁ f₂ x₁ x₂

/-! ### Ranges of the curves -/

-- A monotone curve with limit `L` stays at or below `L`.
private theorem le_of_monotoneOn_tendsto {f : ℝ → ℝ} {L : ℝ} (hm : MonotoneOn f (Ici 0))
    (hL : Tendsto f atTop (𝓝 L)) {x : ℝ} (hx : 0 ≤ x) : f x ≤ L :=
  ge_of_tendsto hL (by
    filter_upwards [eventually_ge_atTop x] with y hy
    exact hm hx (hx.trans hy) hy)

-- A continuous, strictly increasing curve takes every value in `[f 0, L)` at some dose `≥ 0`.
private theorem image_Ici_of_strictMonoOn {f : ℝ → ℝ} {L : ℝ} (hc : ContinuousOn f (Ici 0))
    (hm : StrictMonoOn f (Ici 0)) (hL : Tendsto f atTop (𝓝 L)) :
    f '' Ici 0 = Ico (f 0) L := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx0 : 0 ≤ x := hx
    have h1 : f x < f (x + 1) := hm hx (mem_Ici.2 (by linarith)) (by linarith)
    exact ⟨hm.monotoneOn (mem_Ici.2 le_rfl) hx hx0,
      h1.trans_le (le_of_monotoneOn_tendsto hm.monotoneOn hL (by linarith))⟩
  · rintro ⟨hy0, hyL⟩
    obtain ⟨b, hb, hb0⟩ := ((hL.eventually (lt_mem_nhds hyL)).and
      (eventually_ge_atTop 0)).exists
    obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc hb0 (hc.mono Icc_subset_Ici_self)
      ⟨hy0, hb.le⟩
    exact ⟨x, hx.1, hxy⟩

-- A continuous, strictly decreasing curve takes every value in `(L, f 0]` at some dose `≥ 0`.
private theorem image_Ici_of_strictAntiOn {f : ℝ → ℝ} {L : ℝ} (hc : ContinuousOn f (Ici 0))
    (hm : StrictAntiOn f (Ici 0)) (hL : Tendsto f atTop (𝓝 L)) :
    f '' Ici 0 = Ioc L (f 0) := by
  have h := image_Ici_of_strictMonoOn hc.neg hm.neg hL.neg
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hmem : (-f) x ∈ Ico ((-f) 0) (-L) := h ▸ ⟨x, hx, rfl⟩
    simp only [Pi.neg_apply, mem_Ico, neg_le_neg_iff, neg_lt_neg_iff] at hmem
    exact ⟨hmem.2, hmem.1⟩
  · rintro ⟨hyL, hy0⟩
    have hmem : -y ∈ Ico ((-f) 0) (-L) := by
      simp only [Pi.neg_apply, mem_Ico, neg_le_neg_iff, neg_lt_neg_iff]
      exact ⟨hy0, hyL⟩
    obtain ⟨x, hx, hxy⟩ := h ▸ hmem
    exact ⟨x, hx, by simpa using hxy⟩

-- Under the standing assumptions both curves take the same values on doses `≥ 0`.
private theorem image_eq {f₁ f₂ : ℝ → ℝ} {L : ℝ}
    (hc₁ : ContinuousOn f₁ (Ici 0)) (hc₂ : ContinuousOn f₂ (Ici 0))
    (hm₁ : StrictMonoOn f₁ (Ici 0) ∨ StrictAntiOn f₁ (Ici 0))
    (hm₂ : StrictMonoOn f₂ (Ici 0) ∨ StrictAntiOn f₂ (Ici 0))
    (h0 : f₁ 0 = f₂ 0) (hL₁ : Tendsto f₁ atTop (𝓝 L)) (hL₂ : Tendsto f₂ atTop (𝓝 L)) :
    f₁ '' Ici 0 = f₂ '' Ici 0 := by
  have h01 : (0 : ℝ) ∈ Ici 0 := mem_Ici.2 le_rfl
  have h11 : (1 : ℝ) ∈ Ici 0 := mem_Ici.2 zero_le_one
  rcases hm₁ with hm₁ | hm₁ <;> rcases hm₂ with hm₂ | hm₂
  · rw [image_Ici_of_strictMonoOn hc₁ hm₁ hL₁, image_Ici_of_strictMonoOn hc₂ hm₂ hL₂, h0]
  · have a := hm₁ h01 h11 zero_lt_one
    have b := le_of_monotoneOn_tendsto hm₁.monotoneOn hL₁ zero_le_one
    have c := hm₂ h01 h11 zero_lt_one
    have d := le_of_monotoneOn_tendsto hm₂.antitoneOn.neg hL₂.neg zero_le_one
    simp only [neg_le_neg_iff] at d
    linarith
  · have a := hm₂ h01 h11 zero_lt_one
    have b := le_of_monotoneOn_tendsto hm₂.monotoneOn hL₂ zero_le_one
    have c := hm₁ h01 h11 zero_lt_one
    have d := le_of_monotoneOn_tendsto hm₁.antitoneOn.neg hL₁.neg zero_le_one
    simp only [neg_le_neg_iff] at d
    linarith
  · rw [image_Ici_of_strictAntiOn hc₁ hm₁ hL₁, image_Ici_of_strictAntiOn hc₂ hm₂ hL₂, h0]

/-! ### Equivalent doses -/

-- The equivalent dose of a dose `x ≥ 0` is a dose `≥ 0` with the same response.
private theorem equivDose_spec {f g : ℝ → ℝ} (himg : g '' Ici 0 ⊆ f '' Ici 0) {x : ℝ}
    (hx : 0 ≤ x) : 0 ≤ equivDose f g x ∧ f (equivDose f g x) = g x :=
  Function.invFunOn_pos (himg ⟨x, mem_Ici.2 hx, rfl⟩)

-- It is the only such dose when `f` is injective on doses `≥ 0`.
private theorem eq_equivDose {f g : ℝ → ℝ} (himg : g '' Ici 0 ⊆ f '' Ici 0)
    (hinj : InjOn f (Ici 0)) {x d : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ d) (hfd : f d = g x) :
    d = equivDose f g x :=
  hinj (mem_Ici.2 hd) (mem_Ici.2 (equivDose_spec himg hx).1)
    (hfd.trans (equivDose_spec himg hx).2.symm)

-- The equivalent-dose maps of two curves with the same values undo each other.
private theorem equivDose_equivDose {f g : ℝ → ℝ} (himg : f '' Ici 0 = g '' Ici 0)
    (hinj : InjOn f (Ici 0)) {x : ℝ} (hx : 0 ≤ x) :
    equivDose f g (equivDose g f x) = x := by
  obtain ⟨h1, h2⟩ := equivDose_spec himg.le hx
  obtain ⟨h3, h4⟩ := equivDose_spec himg.symm.le h1
  exact hinj (mem_Ici.2 h3) (mem_Ici.2 hx) (h4.trans h2)

/-! ### Additive functions on the half-line -/

-- A nonnegative additive function on `[0, ∞)` is linear. This is the floor argument of
-- `ProbabilityTheory.eq_mul_of_monotoneOn_of_add` (private in
-- `MathlibExt.Probability.Distributions.ExponentialMemoryless`), where monotonicity follows here
-- from nonnegativity.
private theorem eq_mul_of_add {g : ℝ → ℝ} (hg : ∀ x, 0 ≤ x → 0 ≤ g x)
    (hadd : ∀ x y, 0 ≤ x → 0 ≤ y → g (x + y) = g x + g y) {x : ℝ} (hx : 0 ≤ x) :
    g x = g 1 * x := by
  have h0 : g 0 = 0 := by
    have := hadd 0 0 le_rfl le_rfl
    simp only [add_zero] at this
    linarith
  have hmono : MonotoneOn g (Ici 0) := by
    intro a ha b _ hab
    have := hadd a (b - a) (mem_Ici.1 ha) (by linarith)
    rw [add_sub_cancel] at this
    linarith [hg (b - a) (by linarith)]
  have hnat (y : ℝ) (hy : 0 ≤ y) (n : ℕ) : g (n * y) = n * g y := by
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, hadd _ _ (by positivity) hy, ih]
      ring
  have hr : 0 ≤ g 1 := hg 1 zero_le_one
  have hbound (n : ℕ) : |(n : ℝ) * (g x - g 1 * x)| ≤ g 1 := by
    let m : ℕ := ⌊(n : ℝ) * x⌋₊
    have hlo : (m : ℝ) ≤ (n : ℝ) * x := Nat.floor_le (by positivity)
    have hhi : (n : ℝ) * x ≤ (m : ℝ) + 1 := (Nat.lt_floor_add_one _).le
    have hflo := hmono (show (m : ℝ) ∈ Ici 0 from Nat.cast_nonneg m)
      (show (n : ℝ) * x ∈ Ici 0 from mul_nonneg (Nat.cast_nonneg n) hx) hlo
    have hfhi := hmono (show (n : ℝ) * x ∈ Ici 0 from mul_nonneg (Nat.cast_nonneg n) hx)
      (show (m : ℝ) + 1 ∈ Ici 0 from add_nonneg (Nat.cast_nonneg m) zero_le_one) hhi
    have hcast (j : ℕ) : g j = j * g 1 := by simpa using hnat 1 zero_le_one j
    rw [hcast, hnat x hx] at hflo
    rw [hnat x hx, hadd _ _ (Nat.cast_nonneg _) zero_le_one, hcast] at hfhi
    rw [abs_le]
    constructor
    · nlinarith only [hflo, mul_le_mul_of_nonneg_right hhi hr]
    · nlinarith only [hfhi, mul_le_mul_of_nonneg_right hlo hr]
  by_contra h
  have hd : 0 < |g x - g 1 * x| := abs_pos.mpr (sub_ne_zero.mpr h)
  obtain ⟨n, hn⟩ := exists_nat_gt (g 1 / |g x - g 1 * x|)
  have hb := hbound n
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)] at hb
  exact (not_lt_of_ge hb) ((div_lt_iff₀ hd).mp hn)

/-! ### The consistency condition and proportional equivalent doses -/

section General

variable {f₁ f₂ : ℝ → ℝ}

-- With proportional equivalent doses, both surfaces are `f₁ (x₁ + c * x₂)`.
private theorem surfaces_of_proportional (himg : f₁ '' Ici 0 = f₂ '' Ici 0)
    (hinj₁ : InjOn f₁ (Ici 0)) {c : ℝ} (hc : 0 < c)
    (hg : ∀ x, 0 ≤ x → equivDose f₁ f₂ x = c * x) {x₁ x₂ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) :
    surfaceTwoToOne f₁ f₂ x₁ x₂ = f₁ (x₁ + c * x₂) ∧
      surfaceOneToTwo f₁ f₂ x₁ x₂ = f₁ (x₁ + c * x₂) ∧
      f₁ (x₁ + c * x₂) = f₂ (x₁ / c + x₂) := by
  have hh : equivDose f₂ f₁ x₁ = x₁ / c := by
    have h1 := equivDose_equivDose himg hinj₁ hx₁
    have h2 := hg _ (equivDose_spec himg.le hx₁).1
    rw [h2] at h1
    field_simp
    linarith
  have hsum : 0 ≤ x₁ / c + x₂ := by positivity
  have hkey : f₂ (x₁ / c + x₂) = f₁ (x₁ + c * x₂) := by
    rw [← (equivDose_spec himg.symm.le hsum).2, hg _ hsum]
    congr 1
    field_simp
  refine ⟨by rw [surfaceTwoToOne, hg x₂ hx₂], ?_, hkey.symm⟩
  rw [surfaceOneToTwo, hh, hkey]

-- The consistency condition holds when the equivalent dose of compound 1 is proportional.
private theorem loeweConsistent_of_proportional (himg : f₁ '' Ici 0 = f₂ '' Ici 0)
    (hinj₁ : InjOn f₁ (Ici 0)) {c : ℝ} (hc : 0 < c)
    (hg : ∀ x, 0 ≤ x → equivDose f₁ f₂ x = c * x) : LoeweConsistent f₁ f₂ := by
  intro x₁ x₂ hx₁ hx₂
  obtain ⟨h1, h2, -⟩ := surfaces_of_proportional himg hinj₁ hc hg hx₁ hx₂
  rw [h1, h2]

-- The consistency condition makes the equivalent dose of compound 1 proportional, with a
-- positive factor, and that of compound 2 its inverse.
private theorem proportional_of_loeweConsistent (himg : f₁ '' Ici 0 = f₂ '' Ici 0)
    (hinj₁ : InjOn f₁ (Ici 0)) (hinj₂ : InjOn f₂ (Ici 0)) (h0 : f₁ 0 = f₂ 0)
    (hcons : LoeweConsistent f₁ f₂) :
    ∃ c > 0, (∀ x₂, 0 ≤ x₂ → equivDose f₁ f₂ x₂ = c * x₂) ∧
      (∀ x₁, 0 ≤ x₁ → equivDose f₂ f₁ x₁ = x₁ / c) := by
  set g := equivDose f₁ f₂ with hgdef
  set h := equivDose f₂ f₁ with hhdef
  have hg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ g x ∧ f₁ (g x) = f₂ x := equivDose_spec himg.symm.le hx
  have hh (x : ℝ) (hx : 0 ≤ x) : 0 ≤ h x ∧ f₂ (h x) = f₁ x := equivDose_spec himg.le hx
  have hgh (x : ℝ) (hx : 0 ≤ x) : g (h x) = x := equivDose_equivDose himg hinj₁ hx
  have hhg (x : ℝ) (hx : 0 ≤ x) : h (g x) = x := equivDose_equivDose himg.symm hinj₂ hx
  have hg0 : g 0 = 0 := (eq_equivDose himg.symm.le hinj₁ le_rfl le_rfl h0).symm
  -- Applying `f₁⁻¹` to the consistency condition.
  have hshift (x₁ x₂ : ℝ) (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) : x₁ + g x₂ = g (h x₁ + x₂) := by
    have hs : 0 ≤ h x₁ + x₂ := add_nonneg (hh x₁ hx₁).1 hx₂
    refine hinj₁ (mem_Ici.2 (add_nonneg hx₁ (hg x₂ hx₂).1)) (mem_Ici.2 (hg _ hs).1) ?_
    rw [(hg _ hs).2]
    exact hcons x₁ x₂ hx₁ hx₂
  have hadd (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) : g (u + v) = g u + g v := by
    have := hshift (g u) v (hg u hu).1 hv
    rw [hhg u hu] at this
    exact this.symm
  have hlin (x : ℝ) (hx : 0 ≤ x) : g x = g 1 * x :=
    eq_mul_of_add (fun x hx => (hg x hx).1) hadd hx
  have hc : 0 < g 1 := by
    refine lt_of_le_of_ne (hg 1 zero_le_one).1 fun h1 => ?_
    have := hhg 1 zero_le_one
    rw [← h1, ← hg0, hhg 0 le_rfl] at this
    exact zero_ne_one this
  refine ⟨g 1, hc, hlin, fun x hx => ?_⟩
  have h1 := hgh x hx
  rw [hlin _ (hh x hx).1] at h1
  field_simp
  linarith

-- A positive dose has a positive equivalent dose.
private theorem equivDose_pos (himg : f₁ '' Ici 0 = f₂ '' Ici 0) (hinj₂ : InjOn f₂ (Ici 0))
    (h0 : f₁ 0 = f₂ 0) {x : ℝ} (hx : 0 < x) : 0 < equivDose f₁ f₂ x := by
  refine lt_of_le_of_ne (equivDose_spec himg.symm.le hx.le).1 fun h => ?_
  have h1 := (equivDose_spec himg.symm.le hx.le).2
  rw [← h, h0] at h1
  exact hx.ne (hinj₂ (mem_Ici.2 le_rfl) (mem_Ici.2 hx.le) h1)

-- Under the consistency condition, the isobole of `f₂→₁` at an attained response `y` is the line
-- `x₁ + c * x₂ = f₁⁻¹ y`, and the general isobole equation picks out the same response.
private theorem isoboles_of_proportional (himg : f₁ '' Ici 0 = f₂ '' Ici 0)
    (hinj₁ : InjOn f₁ (Ici 0)) {c : ℝ} (hc : 0 < c)
    (hg : ∀ x, 0 ≤ x → equivDose f₁ f₂ x = c * x) :
    (∀ y ∈ f₁ '' Ici 0, ∀ x₁ x₂, 0 ≤ x₁ → 0 ≤ x₂ →
      (surfaceTwoToOne f₁ f₂ x₁ x₂ = y ↔ x₁ + c * x₂ = Function.invFunOn f₁ (Ici 0) y)) ∧
    (∀ y ∈ f₁ '' Ici 0, ∀ x₁ x₂, 0 ≤ x₁ → 0 ≤ x₂ → (x₁ ≠ 0 ∨ x₂ ≠ 0) →
      (x₁ / Function.invFunOn f₁ (Ici 0) y + x₂ / Function.invFunOn f₂ (Ici 0) y = 1 ↔
        y = surfaceTwoToOne f₁ f₂ x₁ x₂)) := by
  have hiso (y : ℝ) (hy : y ∈ f₁ '' Ici 0) (x₁ x₂ : ℝ) (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) :
      surfaceTwoToOne f₁ f₂ x₁ x₂ = y ↔ x₁ + c * x₂ = Function.invFunOn f₁ (Ici 0) y := by
    obtain ⟨hX, hfX⟩ := Function.invFunOn_pos (f := f₁) (s := Ici 0) hy
    rw [(surfaces_of_proportional himg hinj₁ hc hg hx₁ hx₂).1]
    constructor
    · intro h
      exact hinj₁ (mem_Ici.2 (by positivity)) hX (h.trans hfX.symm)
    · intro h
      rw [h, hfX]
  refine ⟨hiso, fun y hy x₁ x₂ hx₁ hx₂ hne => ?_⟩
  obtain ⟨hX₁, hfX₁⟩ := Function.invFunOn_pos (f := f₁) (s := Ici 0) hy
  have hy₂ : y ∈ f₂ '' Ici 0 := himg ▸ hy
  obtain ⟨hX₂, hfX₂⟩ := Function.invFunOn_pos (f := f₂) (s := Ici 0) hy₂
  have hrel : Function.invFunOn f₁ (Ici 0) y = c * Function.invFunOn f₂ (Ici 0) y := by
    refine hinj₁ hX₁ (mem_Ici.2 (mul_nonneg hc.le (mem_Ici.1 hX₂))) ?_
    rw [hfX₁, ← hg _ (mem_Ici.1 hX₂), (equivDose_spec himg.symm.le (mem_Ici.1 hX₂)).2, hfX₂]
  have hpos : 0 < x₁ + c * x₂ := by
    rcases hne with h | h
    · have := lt_of_le_of_ne hx₁ (Ne.symm h)
      positivity
    · have := lt_of_le_of_ne hx₂ (Ne.symm h)
      positivity
  rw [@eq_comm _ y, hiso y hy x₁ x₂ hx₁ hx₂, hrel]
  generalize Function.invFunOn f₂ (Ici 0) y = X₂ at hX₂ ⊢
  rcases (mem_Ici.1 hX₂).eq_or_lt with h | h
  · rw [← h]
    simp only [mul_zero, div_zero, add_zero]
    constructor
    · intro h01
      exact absurd h01 zero_ne_one
    · intro h1
      exact absurd h1 hpos.ne'
  · have hsum : x₁ / (c * X₂) + x₂ / X₂ = (x₁ + c * x₂) / (c * X₂) := by
      field_simp
    rw [hsum, div_eq_one_iff_eq (by positivity)]

-- The general part of the theorem, for curves satisfying the standing assumptions.
private theorem general_part {L : ℝ}
    (hc₁ : ContinuousOn f₁ (Ici 0)) (hc₂ : ContinuousOn f₂ (Ici 0))
    (hm₁ : StrictMonoOn f₁ (Ici 0) ∨ StrictAntiOn f₁ (Ici 0))
    (hm₂ : StrictMonoOn f₂ (Ici 0) ∨ StrictAntiOn f₂ (Ici 0))
    (h0 : f₁ 0 = f₂ 0) (hL₁ : Tendsto f₁ atTop (𝓝 L)) (hL₂ : Tendsto f₂ atTop (𝓝 L)) :
    (∀ x₂, 0 ≤ x₂ → 0 ≤ equivDose f₁ f₂ x₂ ∧ f₁ (equivDose f₁ f₂ x₂) = f₂ x₂ ∧
      ∀ x₁, 0 ≤ x₁ → f₁ x₁ = f₂ x₂ → x₁ = equivDose f₁ f₂ x₂) ∧
    (∀ x₁, 0 ≤ x₁ → 0 ≤ equivDose f₂ f₁ x₁ ∧ f₂ (equivDose f₂ f₁ x₁) = f₁ x₁ ∧
      ∀ x₂, 0 ≤ x₂ → f₂ x₂ = f₁ x₁ → x₂ = equivDose f₂ f₁ x₁) ∧
    (LoeweConsistent f₁ f₂ ↔ ∃ c > 0, (∀ x₂, 0 ≤ x₂ → equivDose f₁ f₂ x₂ = c * x₂) ∧
      ∀ x₁, 0 ≤ x₁ → equivDose f₂ f₁ x₁ = x₁ / c) ∧
    (LoeweConsistent f₁ f₂ ↔ ∃ c > 0, ∀ x₂, 0 < x₂ →
      Real.log (equivDose f₁ f₂ x₂) = Real.log c + Real.log x₂) ∧
    (LoeweConsistent f₁ f₂ ↔
      ∃ c > 0, ∀ u, f₂ (Real.exp u) = f₁ (Real.exp (Real.log c + u))) ∧
    (LoeweConsistent f₁ f₂ → ∃ c > 0, (∀ x₂, 0 ≤ x₂ → equivDose f₁ f₂ x₂ = c * x₂) ∧
      (∀ x₁ x₂, 0 ≤ x₁ → 0 ≤ x₂ →
        surfaceTwoToOne f₁ f₂ x₁ x₂ = f₁ (x₁ + c * x₂) ∧
        surfaceOneToTwo f₁ f₂ x₁ x₂ = f₁ (x₁ + c * x₂) ∧
        f₁ (x₁ + c * x₂) = f₂ (x₁ / c + x₂)) ∧
      (∀ y ∈ f₁ '' Ici 0, ∀ x₁ x₂, 0 ≤ x₁ → 0 ≤ x₂ →
        (surfaceTwoToOne f₁ f₂ x₁ x₂ = y ↔ x₁ + c * x₂ = Function.invFunOn f₁ (Ici 0) y)) ∧
      (∀ y ∈ f₁ '' Ici 0, ∀ x₁ x₂, 0 ≤ x₁ → 0 ≤ x₂ → (x₁ ≠ 0 ∨ x₂ ≠ 0) →
        (x₁ / Function.invFunOn f₁ (Ici 0) y + x₂ / Function.invFunOn f₂ (Ici 0) y = 1 ↔
          y = surfaceTwoToOne f₁ f₂ x₁ x₂))) := by
  have himg := image_eq hc₁ hc₂ hm₁ hm₂ h0 hL₁ hL₂
  have hinj₁ : InjOn f₁ (Ici 0) := hm₁.elim StrictMonoOn.injOn StrictAntiOn.injOn
  have hinj₂ : InjOn f₂ (Ici 0) := hm₂.elim StrictMonoOn.injOn StrictAntiOn.injOn
  have hg0 : equivDose f₁ f₂ 0 = 0 :=
    (eq_equivDose himg.symm.le hinj₁ le_rfl le_rfl h0).symm
  -- Proportionality of the first equivalent dose alone gives the condition.
  have hback : (∃ c > 0, ∀ x, 0 ≤ x → equivDose f₁ f₂ x = c * x) → LoeweConsistent f₁ f₂ :=
    fun ⟨c, hc, hg⟩ => loeweConsistent_of_proportional himg hinj₁ hc hg
  refine ⟨fun x₂ hx₂ => ⟨(equivDose_spec himg.symm.le hx₂).1,
      (equivDose_spec himg.symm.le hx₂).2, fun x₁ hx₁ h => eq_equivDose himg.symm.le hinj₁ hx₂
        hx₁ h⟩,
    fun x₁ hx₁ => ⟨(equivDose_spec himg.le hx₁).1, (equivDose_spec himg.le hx₁).2,
      fun x₂ hx₂ h => eq_equivDose himg.le hinj₂ hx₁ hx₂ h⟩,
    ⟨proportional_of_loeweConsistent himg hinj₁ hinj₂ h0,
      fun ⟨c, hc, hg, _⟩ => hback ⟨c, hc, hg⟩⟩, ⟨fun h => ?_, fun ⟨c, hc, hlog⟩ => ?_⟩,
    ⟨fun h => ?_, fun ⟨c, hc, hshift⟩ => ?_⟩, fun h => ?_⟩
  · obtain ⟨c, hc, hg, -⟩ := proportional_of_loeweConsistent himg hinj₁ hinj₂ h0 h
    exact ⟨c, hc, fun x hx => by rw [hg x hx.le, Real.log_mul hc.ne' hx.ne']⟩
  · refine hback ⟨c, hc, fun x hx => ?_⟩
    rcases hx.eq_or_lt with h | h
    · rw [← h, hg0, mul_zero]
    · have hpos := equivDose_pos himg hinj₂ h0 h
      refine Real.log_injOn_pos (mem_Ioi.2 hpos) (mem_Ioi.2 (mul_pos hc h)) ?_
      rw [hlog x h, Real.log_mul hc.ne' h.ne']
  · obtain ⟨c, hc, hg, -⟩ := proportional_of_loeweConsistent himg hinj₁ hinj₂ h0 h
    refine ⟨c, hc, fun u => ?_⟩
    rw [Real.exp_add, Real.exp_log hc, ← hg _ (Real.exp_pos u).le,
      (equivDose_spec himg.symm.le (Real.exp_pos u).le).2]
  · refine hback ⟨c, hc, fun x hx => ?_⟩
    rcases hx.eq_or_lt with h | h
    · rw [← h, hg0, mul_zero]
    · refine hinj₁ (mem_Ici.2 (equivDose_spec himg.symm.le hx).1)
        (mem_Ici.2 (mul_nonneg hc.le hx)) ?_
      have := hshift (Real.log x)
      rw [Real.exp_add, Real.exp_log hc, Real.exp_log h] at this
      rw [(equivDose_spec himg.symm.le hx).2, this]
  · obtain ⟨c, hc, hg, -⟩ := proportional_of_loeweConsistent himg hinj₁ hinj₂ h0 h
    exact ⟨c, hc, hg, fun x₁ x₂ hx₁ hx₂ => surfaces_of_proportional himg hinj₁ hc hg hx₁ hx₂,
      isoboles_of_proportional himg hinj₁ hc hg⟩

end General

/-! ### Hill curves -/

section Hill

-- The source's four-parameter Hill curve is the library's baseline-plus-increment response.
theorem hill_eq_response {y₀ yInf e s x : ℝ} (he : 0 < e) (hx : 0 ≤ x) :
    yInf + (y₀ - yInf) / (1 + (x / e) ^ s) = response y₀ (yInf - y₀) e s x := by
  have hes : 0 < e ^ s := Real.rpow_pos_of_pos he s
  have hxs : 0 ≤ x ^ s := Real.rpow_nonneg hx s
  rw [response_eq, Real.div_rpow hx he.le]
  field_simp
  ring

private theorem response_neg (E0 Emax K h C : ℝ) :
    response E0 Emax K h C = -response (-E0) (-Emax) K h C := by
  simp only [response_eq]
  ring

-- A Hill curve with `e > 0`, `s > 0` and `y₀ ≠ y∞` satisfies the standing assumptions.
private theorem hill_props {f : ℝ → ℝ} {y₀ yInf e s : ℝ} (he : 0 < e) (hs : 0 < s)
    (hy : y₀ ≠ yInf) (hf : ∀ x, 0 ≤ x → f x = yInf + (y₀ - yInf) / (1 + (x / e) ^ s)) :
    ContinuousOn f (Ici 0) ∧ (StrictMonoOn f (Ici 0) ∨ StrictAntiOn f (Ici 0)) ∧
      f 0 = y₀ ∧ Tendsto f atTop (𝓝 yInf) ∧
      ∀ x, 0 ≤ x → f x = response y₀ (yInf - y₀) e s x := by
  have hresp (x : ℝ) (hx : 0 ≤ x) : f x = response y₀ (yInf - y₀) e s x := by
    rw [hf x hx, hill_eq_response he hx]
  refine ⟨?_, ?_, ?_, ?_, hresp⟩
  · refine ContinuousOn.congr (f := fun x => yInf + (y₀ - yInf) / (1 + (x / e) ^ s)) ?_
      (fun x hx => hf x hx)
    refine continuousOn_const.add (continuousOn_const.div ?_ fun x hx => ?_)
    · exact continuousOn_const.add
        (ContinuousOn.rpow_const (f := fun x : ℝ => x / e) (continuousOn_id.div_const e)
          fun _ _ => Or.inr hs.le)
    · have : 0 ≤ (x / e) ^ s := Real.rpow_nonneg (div_nonneg (mem_Ici.1 hx) he.le) s
      positivity
  · rcases lt_or_gt_of_ne hy with h | h
    · left
      intro a ha b hb hab
      rw [hresp a ha, hresp b hb]
      exact response_strictMonoOn he hs (by linarith) ha hb hab
    · right
      intro a ha b hb hab
      rw [hresp a ha, hresp b hb, response_neg, response_neg y₀]
      exact neg_lt_neg (response_strictMonoOn he hs (by linarith) ha hb hab)
  · rw [hf 0 le_rfl, zero_div, Real.zero_rpow hs.ne', add_zero, div_one]
    ring
  · have hev : (fun x => response y₀ (yInf - y₀) e s x) =ᶠ[atTop] f := by
      filter_upwards [eventually_ge_atTop 0] with x hx
      exact (hresp x hx).symm
    refine Tendsto.congr' hev ?_
    rcases le_or_gt y₀ yInf with h | h
    · have := response_tendsto (E0 := y₀) he hs (sub_nonneg.2 h)
      rwa [add_sub_cancel] at this
    · have := (response_tendsto (E0 := -y₀) (Emax := -(yInf - y₀)) he hs
        (by linarith)).neg
      simp only [← response_neg] at this
      convert this using 2
      ring

-- Two Hill curves that are horizontal shifts of each other on the log-dose axis have equal
-- baselines, maximal effects and slopes, and the shift factor is `e₁ / e₂`.
private theorem hill_shift_spec {f₁ f₂ : ℝ → ℝ} {y₀₁ yInf₁ e₁ s₁ y₀₂ yInf₂ e₂ s₂ c : ℝ}
    (he₁ : 0 < e₁) (hs₁ : 0 < s₁) (hy₁ : y₀₁ ≠ yInf₁)
    (he₂ : 0 < e₂) (hs₂ : 0 < s₂) (hy₂ : y₀₂ ≠ yInf₂)
    (hf₁ : ∀ x, 0 ≤ x → f₁ x = yInf₁ + (y₀₁ - yInf₁) / (1 + (x / e₁) ^ s₁))
    (hf₂ : ∀ x, 0 ≤ x → f₂ x = yInf₂ + (y₀₂ - yInf₂) / (1 + (x / e₂) ^ s₂))
    (hc : 0 < c) (hshift : ∀ u, f₂ (Real.exp u) = f₁ (Real.exp (Real.log c + u))) :
    y₀₁ = y₀₂ ∧ yInf₁ = yInf₂ ∧ s₁ = s₂ ∧ c = e₁ / e₂ := by
  obtain ⟨hc₁, -, h0₁, hL₁, -⟩ := hill_props he₁ hs₁ hy₁ hf₁
  obtain ⟨hc₂, -, h0₂, hL₂, -⟩ := hill_props he₂ hs₂ hy₂ hf₂
  have hfun : (fun u => f₂ (Real.exp u)) = fun u => f₁ (Real.exp (Real.log c + u)) :=
    funext hshift
  -- Limits at infinite dose.
  have hinf₂ : Tendsto (fun u => f₂ (Real.exp u)) atTop (𝓝 yInf₂) :=
    hL₂.comp Real.tendsto_exp_atTop
  have hinf₁ : Tendsto (fun u => f₁ (Real.exp (Real.log c + u))) atTop (𝓝 yInf₁) :=
    hL₁.comp (Real.tendsto_exp_atTop.comp (tendsto_atTop_add_const_left _ _ tendsto_id))
  have hInf : yInf₁ = yInf₂ := tendsto_nhds_unique (hfun ▸ hinf₂) hinf₁ |>.symm
  -- Limits at zero dose.
  have hexp : Tendsto Real.exp atBot (𝓝[Ici 0] 0) :=
    Real.tendsto_exp_atBot_nhdsGT.mono_right (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hzero₂ : Tendsto (fun u => f₂ (Real.exp u)) atBot (𝓝 y₀₂) :=
    h0₂ ▸ ((hc₂ 0 (mem_Ici.2 le_rfl)).tendsto.comp hexp)
  have hzero₁ : Tendsto (fun u => f₁ (Real.exp (Real.log c + u))) atBot (𝓝 y₀₁) :=
    h0₁ ▸ ((hc₁ 0 (mem_Ici.2 le_rfl)).tendsto.comp
      (hexp.comp (tendsto_atBot_add_const_left _ _ tendsto_id)))
  have hZero : y₀₁ = y₀₂ := tendsto_nhds_unique (hfun ▸ hzero₂) hzero₁ |>.symm
  -- Equal powers at every positive dose.
  have hpow (x : ℝ) (hx : 0 < x) : (x / e₂) ^ s₂ = (c * x / e₁) ^ s₁ := by
    have h := hshift (Real.log x)
    rw [Real.exp_add, Real.exp_log hc, Real.exp_log hx, hf₂ x hx.le,
      hf₁ _ (mul_pos hc hx).le, ← hZero, ← hInf] at h
    have hd : y₀₁ - yInf₁ ≠ 0 := sub_ne_zero.2 hy₁
    have h1 : 0 < 1 + (x / e₂) ^ s₂ := by
      have := Real.rpow_nonneg (div_nonneg hx.le he₂.le) s₂
      positivity
    have h2 : 0 < 1 + (c * x / e₁) ^ s₁ := by
      have := Real.rpow_nonneg (div_nonneg (mul_pos hc hx).le he₁.le) s₁
      positivity
    have h3 : (y₀₁ - yInf₁) / (1 + (x / e₂) ^ s₂) = (y₀₁ - yInf₁) / (1 + (c * x / e₁) ^ s₁) := by
      linarith
    rw [div_eq_div_iff h1.ne' h2.ne'] at h3
    have h4 := mul_left_cancel₀ hd h3
    linarith
  -- At `x = e₂` the shift factor is `e₁ / e₂`.
  have hce : c * e₂ / e₁ = 1 := by
    have h := hpow e₂ he₂
    rw [div_self he₂.ne', Real.one_rpow] at h
    refine Real.rpow_left_injOn hs₁.ne' (by positivity : (0 : ℝ) ≤ c * e₂ / e₁)
      (show (0 : ℝ) ≤ 1 from zero_le_one) ?_
    simp only [Real.one_rpow]
    exact h.symm
  have hcval : c = e₁ / e₂ := by
    field_simp at hce ⊢
    linarith
  -- At `x = 2 e₂` the slopes agree.
  have hs : s₁ = s₂ := by
    have h := hpow (2 * e₂) (by positivity)
    have h2 : c * (2 * e₂) / e₁ = 2 := by
      rw [hcval]
      field_simp
    rw [h2, mul_div_assoc, div_self he₂.ne', mul_one] at h
    exact le_antisymm ((Real.rpow_le_rpow_left_iff one_lt_two).1 h.ge)
      ((Real.rpow_le_rpow_left_iff one_lt_two).1 h.le)
  exact ⟨hZero, hInf, hs, hcval⟩

-- Hill curves with equal baseline, maximal effect and slope are dose rescalings of each other.
private theorem hill_rescale {f₁ f₂ : ℝ → ℝ} {y₀ yInf e₁ e₂ s : ℝ} (he₁ : 0 < e₁) (he₂ : 0 < e₂)
    (hf₁ : ∀ x, 0 ≤ x → f₁ x = yInf + (y₀ - yInf) / (1 + (x / e₁) ^ s))
    (hf₂ : ∀ x, 0 ≤ x → f₂ x = yInf + (y₀ - yInf) / (1 + (x / e₂) ^ s)) {x : ℝ} (hx : 0 ≤ x) :
    f₁ (e₁ / e₂ * x) = f₂ x := by
  rw [hf₁ _ (by positivity), hf₂ x hx]
  congr 3
  field_simp

-- The two-curve Hill part of the theorem.
private theorem hill_part {f₁ f₂ : ℝ → ℝ} {y₀₁ yInf₁ e₁ s₁ y₀₂ yInf₂ e₂ s₂ : ℝ}
    (he₁ : 0 < e₁) (hs₁ : 0 < s₁) (hy₁ : y₀₁ ≠ yInf₁)
    (he₂ : 0 < e₂) (hs₂ : 0 < s₂) (hy₂ : y₀₂ ≠ yInf₂)
    (hf₁ : ∀ x, 0 ≤ x → f₁ x = yInf₁ + (y₀₁ - yInf₁) / (1 + (x / e₁) ^ s₁))
    (hf₂ : ∀ x, 0 ≤ x → f₂ x = yInf₂ + (y₀₂ - yInf₂) / (1 + (x / e₂) ^ s₂)) :
    ((∃ c > 0, ∀ u, f₂ (Real.exp u) = f₁ (Real.exp (Real.log c + u))) ↔
      y₀₁ = y₀₂ ∧ yInf₁ = yInf₂ ∧ s₁ = s₂) ∧
    (∀ c > 0, (∀ u, f₂ (Real.exp u) = f₁ (Real.exp (Real.log c + u))) → c = e₁ / e₂) ∧
    (y₀₁ = y₀₂ → yInf₁ = yInf₂ →
      (LoeweConsistent f₁ f₂ ↔ s₁ = s₂) ∧
      (s₁ = s₂ → ∀ x, 0 ≤ x → equivDose f₁ f₂ x = e₁ / e₂ * x)) := by
  have hshift_iff : (∃ c > 0, ∀ u, f₂ (Real.exp u) = f₁ (Real.exp (Real.log c + u))) ↔
      y₀₁ = y₀₂ ∧ yInf₁ = yInf₂ ∧ s₁ = s₂ := by
    constructor
    · rintro ⟨c, hc, hshift⟩
      obtain ⟨h1, h2, h3, -⟩ := hill_shift_spec he₁ hs₁ hy₁ he₂ hs₂ hy₂ hf₁ hf₂ hc hshift
      exact ⟨h1, h2, h3⟩
    · rintro ⟨rfl, rfl, rfl⟩
      refine ⟨e₁ / e₂, by positivity, fun u => ?_⟩
      rw [Real.exp_add, Real.exp_log (by positivity)]
      exact (hill_rescale he₁ he₂ hf₁ hf₂ (Real.exp_pos u).le).symm
  refine ⟨hshift_iff, fun c hc hshift =>
    (hill_shift_spec he₁ hs₁ hy₁ he₂ hs₂ hy₂ hf₁ hf₂ hc hshift).2.2.2, fun h0 hInf => ?_⟩
  obtain ⟨hc₁, hm₁, h0₁, hL₁, -⟩ := hill_props he₁ hs₁ hy₁ hf₁
  obtain ⟨hc₂, hm₂, h0₂, hL₂, -⟩ := hill_props he₂ hs₂ hy₂ hf₂
  obtain ⟨hE, -, -, -, hS, -⟩ := general_part hc₁ hc₂ hm₁ hm₂ (by rw [h0₁, h0₂, h0])
    hL₁ (hInf ▸ hL₂)
  refine ⟨hS.trans (hshift_iff.trans ⟨fun h => h.2.2, fun h => ⟨h0, hInf, h⟩⟩),
    fun hs x hx => ?_⟩
  subst h0 hInf hs
  exact ((hE x hx).2.2 _ (by positivity) (hill_rescale he₁ he₂ hf₁ hf₂ hx)).symm

end Hill

/-! ### The theorem -/

/-- **Loewe additivity consistency condition.** Let `f₁ f₂ : ℝ → ℝ` be dose–response curves that
are continuous and strictly monotone (increasing or decreasing) on doses `x ≥ 0`, with the same
response at zero dose, `f₁ 0 = f₂ 0`, and the same limit `L` as the dose tends to infinity. Write
`X₁ = Function.invFunOn f₁ (Set.Ici 0)` and `X₂ = Function.invFunOn f₂ (Set.Ici 0)` for the
inverses of the curves on doses `x ≥ 0`. Then:

* every dose `x₂ ≥ 0` has the response-equivalent dose `equivDose f₁ f₂ x₂ = X₁ (f₂ x₂) ≥ 0`, the
  only dose `x₁ ≥ 0` with `f₁ x₁ = f₂ x₂`; likewise every dose `x₁ ≥ 0` has the
  response-equivalent dose `equivDose f₂ f₁ x₁`, the only dose `x₂ ≥ 0` with `f₂ x₂ = f₁ x₁`;
* the curves satisfy the Loewe additivity consistency condition `LoeweConsistent f₁ f₂` if and
  only if a dose and its equivalent are proportional: there is `c > 0` with
  `equivDose f₁ f₂ x₂ = c * x₂` and `equivDose f₂ f₁ x₁ = x₁ / c` for all `x₁, x₂ ≥ 0`;
* equivalently, there is `c > 0` with `log (equivDose f₁ f₂ x₂) = log c + log x₂` for all
  `x₂ > 0`;
* equivalently, the curves are horizontal shifts of each other on the log-dose axis: there is
  `c > 0` with `f₂ (exp u) = f₁ (exp (log c + u))` for every real `u`;
* if the condition holds, there is `c > 0` with `equivDose f₁ f₂ x₂ = c * x₂` for all `x₂ ≥ 0`
  such that, for all `x₁, x₂ ≥ 0`: both surfaces equal `f₁ (x₁ + c * x₂) = f₂ (x₁ / c + x₂)`;
  for every response `y` that `f₁` takes at a dose `≥ 0`, `surfaceTwoToOne f₁ f₂ x₁ x₂ = y` if and
  only if `x₁ + c * x₂ = X₁ y`, so the isoboles are parallel straight lines; and, when `x₁` and
  `x₂` are not both `0`, such a `y` solves the general isobole equation
  `x₁ / X₁ y + x₂ / X₂ y = 1` if and only if `y = surfaceTwoToOne f₁ f₂ x₁ x₂`, so the general
  isobole surface coincides with both surfaces. (With Lean's `x / 0 = 0`, the response `f₁ 0`,
  where `X₁` and `X₂` vanish, never solves it.)

For Hill curves, functions with `f x = y∞ + (y₀ - y∞) / (1 + (x / e) ^ s)` for doses `x ≥ 0`
(`y∞` is `yInf` in Lean), with real powers, `e > 0`, `s > 0` and `y₀ ≠ y∞`:

* each is continuous and strictly monotone on doses `x ≥ 0`, with `f 0 = y₀` and limit `y∞`, and
  agrees there with `MathlibExt.Biology.Biophysics.Pharmacodynamics.response y₀ (y∞ - y₀) e s`;
* two Hill curves are horizontal shifts of each other on the log-dose axis, in the sense above,
  if and only if they have the same baseline `y₀`, the same maximal effect `y∞` and the same
  slope `s`, and then the factor is `c = e₁ / e₂`;
* two Hill curves with the same baseline and the same maximal effect satisfy the consistency
  condition if and only if their slopes are equal, and then `equivDose f₁ f₂ x₂ = e₁ / e₂ * x₂`
  for all `x₂ ≥ 0`.

The source assumes the curves twice continuously differentiable; the theorem assumes only that
they are continuous.

Source: S. Lederer, T. M. H. Dijkstra and T. Heskes, "Additive dose response models: explicit
formulation and the Loewe additivity consistency condition", Front. Pharmacol. 9 (2018), 31,
Section 2.1.1 and Eq. (1) (the curves and Hill curves), Section 2.2, Eqs. (4)–(11), Theorem 1 and
Corollary 1. -/
theorem loewe_additivity_consistency_condition :
    (∀ (f₁ f₂ : ℝ → ℝ) (L : ℝ),
      ContinuousOn f₁ (Ici 0) → ContinuousOn f₂ (Ici 0) →
      (StrictMonoOn f₁ (Ici 0) ∨ StrictAntiOn f₁ (Ici 0)) →
      (StrictMonoOn f₂ (Ici 0) ∨ StrictAntiOn f₂ (Ici 0)) →
      f₁ 0 = f₂ 0 → Tendsto f₁ atTop (𝓝 L) → Tendsto f₂ atTop (𝓝 L) →
      (∀ x₂, 0 ≤ x₂ → 0 ≤ equivDose f₁ f₂ x₂ ∧ f₁ (equivDose f₁ f₂ x₂) = f₂ x₂ ∧
        ∀ x₁, 0 ≤ x₁ → f₁ x₁ = f₂ x₂ → x₁ = equivDose f₁ f₂ x₂) ∧
      (∀ x₁, 0 ≤ x₁ → 0 ≤ equivDose f₂ f₁ x₁ ∧ f₂ (equivDose f₂ f₁ x₁) = f₁ x₁ ∧
        ∀ x₂, 0 ≤ x₂ → f₂ x₂ = f₁ x₁ → x₂ = equivDose f₂ f₁ x₁) ∧
      (LoeweConsistent f₁ f₂ ↔ ∃ c > 0, (∀ x₂, 0 ≤ x₂ → equivDose f₁ f₂ x₂ = c * x₂) ∧
        ∀ x₁, 0 ≤ x₁ → equivDose f₂ f₁ x₁ = x₁ / c) ∧
      (LoeweConsistent f₁ f₂ ↔ ∃ c > 0, ∀ x₂, 0 < x₂ →
        Real.log (equivDose f₁ f₂ x₂) = Real.log c + Real.log x₂) ∧
      (LoeweConsistent f₁ f₂ ↔
        ∃ c > 0, ∀ u, f₂ (Real.exp u) = f₁ (Real.exp (Real.log c + u))) ∧
      (LoeweConsistent f₁ f₂ → ∃ c > 0, (∀ x₂, 0 ≤ x₂ → equivDose f₁ f₂ x₂ = c * x₂) ∧
        (∀ x₁ x₂, 0 ≤ x₁ → 0 ≤ x₂ →
          surfaceTwoToOne f₁ f₂ x₁ x₂ = f₁ (x₁ + c * x₂) ∧
          surfaceOneToTwo f₁ f₂ x₁ x₂ = f₁ (x₁ + c * x₂) ∧
          f₁ (x₁ + c * x₂) = f₂ (x₁ / c + x₂)) ∧
        (∀ y ∈ f₁ '' Ici 0, ∀ x₁ x₂, 0 ≤ x₁ → 0 ≤ x₂ →
          (surfaceTwoToOne f₁ f₂ x₁ x₂ = y ↔ x₁ + c * x₂ = Function.invFunOn f₁ (Ici 0) y)) ∧
        (∀ y ∈ f₁ '' Ici 0, ∀ x₁ x₂, 0 ≤ x₁ → 0 ≤ x₂ → (x₁ ≠ 0 ∨ x₂ ≠ 0) →
          (x₁ / Function.invFunOn f₁ (Ici 0) y + x₂ / Function.invFunOn f₂ (Ici 0) y = 1 ↔
            y = surfaceTwoToOne f₁ f₂ x₁ x₂)))) ∧
    (∀ (f : ℝ → ℝ) (y₀ yInf e s : ℝ), 0 < e → 0 < s → y₀ ≠ yInf →
      (∀ x, 0 ≤ x → f x = yInf + (y₀ - yInf) / (1 + (x / e) ^ s)) →
      ContinuousOn f (Ici 0) ∧ (StrictMonoOn f (Ici 0) ∨ StrictAntiOn f (Ici 0)) ∧
        f 0 = y₀ ∧ Tendsto f atTop (𝓝 yInf) ∧
        ∀ x, 0 ≤ x → f x = response y₀ (yInf - y₀) e s x) ∧
    (∀ (f₁ f₂ : ℝ → ℝ) (y₀₁ yInf₁ e₁ s₁ y₀₂ yInf₂ e₂ s₂ : ℝ),
      0 < e₁ → 0 < s₁ → y₀₁ ≠ yInf₁ → 0 < e₂ → 0 < s₂ → y₀₂ ≠ yInf₂ →
      (∀ x, 0 ≤ x → f₁ x = yInf₁ + (y₀₁ - yInf₁) / (1 + (x / e₁) ^ s₁)) →
      (∀ x, 0 ≤ x → f₂ x = yInf₂ + (y₀₂ - yInf₂) / (1 + (x / e₂) ^ s₂)) →
      ((∃ c > 0, ∀ u, f₂ (Real.exp u) = f₁ (Real.exp (Real.log c + u))) ↔
        y₀₁ = y₀₂ ∧ yInf₁ = yInf₂ ∧ s₁ = s₂) ∧
      (∀ c > 0, (∀ u, f₂ (Real.exp u) = f₁ (Real.exp (Real.log c + u))) → c = e₁ / e₂) ∧
      (y₀₁ = y₀₂ → yInf₁ = yInf₂ →
        (LoeweConsistent f₁ f₂ ↔ s₁ = s₂) ∧
        (s₁ = s₂ → ∀ x₂, 0 ≤ x₂ → equivDose f₁ f₂ x₂ = e₁ / e₂ * x₂))) :=
  ⟨fun _ _ _ hc₁ hc₂ hm₁ hm₂ h0 hL₁ hL₂ => general_part hc₁ hc₂ hm₁ hm₂ h0 hL₁ hL₂,
    fun _ _ _ _ _ he hs hy hf => hill_props he hs hy hf,
    fun _ _ _ _ _ _ _ _ _ _ he₁ hs₁ hy₁ he₂ hs₂ hy₂ hf₁ hf₂ =>
      hill_part he₁ hs₁ hy₁ he₂ hs₂ hy₂ hf₁ hf₂⟩

end Domains.Biology.Biophysics.LoeweAdditivityConsistency

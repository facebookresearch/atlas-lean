/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Support functions of menus

For a finite type `Z`, lotteries are points `p : Z → ℝ` in the probability simplex
`MathlibExt.Economics.MenuSupportFunctionsWanted.lotterySimplex`, utility vectors are points
`u : Z → ℝ` on the tangent sphere
`MathlibExt.Economics.MenuSupportFunctionsWanted.tangentSphere`, and the support function
`MathlibExt.Economics.MenuSupportFunctionsWanted.supportFunction` of a menu `A` is the
supremum of the dot products `u · p` over `p ∈ A`. This module also provides the uniform
lottery `MathlibExt.Economics.MenuSupportFunctionsWanted.uniformLottery` and the Minkowski
mixture `MathlibExt.Economics.MenuSupportFunctionsWanted.menuMixture` of two menus.

## Main results

* `MathlibExt.Economics.MenuSupportFunctionsWanted.
  menuSupportFunctions_mixture_union_singleton_ball`: for a finite `Z` with `|Z| ≥ 2`,
  nonempty closed menus `A, B ⊆ Δ(Z)`, `lam ∈ [0, 1]` and `u ∈ U`, the maxima over `A` and
  `B` are attained, the support functions are continuous on `U`, mixtures linearize the
  support function for convex menus, unions take the pointwise maximum, singletons evaluate
  the dot product (hence `σ_{p*} = 0`), and the `ε`-ball around `p*` in `Δ(Z)` has constant
  support value `ε` for `0 ≤ ε ≤ 1 / |Z|`.

## References

* T. Sarver, "Anticipating regret: why fewer options may be better", _Econometrica_ 76(2)
  (2008), 263–305, https://doi.org/10.1111/j.1468-0262.2008.00834.x, Appendix A, Lemma 6
  (p. 289). Part 1 is Lemma 6, part 2 (cited by Sarver to Rockafellar (1970) and Schneider
  (1993, Theorem 1.7.5)); part 2 is used by Sarver in Appendix C.4.
-/

@[expose] public section

namespace MathlibExt.Economics.MenuSupportFunctionsWanted

def lotterySimplex (Z : Type*) [Fintype Z] : Set (Z → ℝ) :=
  {p | (∀ z, 0 ≤ p z) ∧ ∑ z, p z = 1}

noncomputable def uniformLottery (Z : Type*) [Fintype Z] : Z → ℝ :=
  fun _ => 1 / (Fintype.card Z : ℝ)

def tangentSphere (Z : Type*) [Fintype Z] : Set (Z → ℝ) :=
  {u | ∑ z, u z = 0 ∧ ∑ z, u z ^ 2 = 1}

noncomputable def supportFunction (Z : Type*) [Fintype Z] (A : Set (Z → ℝ)) :
    (Z → ℝ) → ℝ :=
  fun u => sSup ((fun p => ∑ z, u z * p z) '' A)

def menuMixture (Z : Type*) (A B : Set (Z → ℝ)) (lam : ℝ) : Set (Z → ℝ) :=
  {p | ∃ a ∈ A, ∃ b ∈ B, p = fun z => lam * a z + (1 - lam) * b z}

/-- The dot product `u · p`, as a function of `p`, is continuous. -/
private theorem continuous_dot (Z : Type*) [Fintype Z] (u : Z → ℝ) :
    Continuous fun p : Z → ℝ => ∑ z, u z * p z :=
  continuous_finsetSum _ fun z _ => continuous_const.mul (continuous_apply z)

/-- The lottery simplex
`MathlibExt.Economics.MenuSupportFunctionsWanted.lotterySimplex` is closed: it is
Mathlib's `stdSimplex ℝ Z`. -/
private theorem isClosed_lotterySimplex (Z : Type*) [Fintype Z] :
    IsClosed (lotterySimplex Z) :=
  isClosed_stdSimplex ℝ Z

/-- The lottery simplex
`MathlibExt.Economics.MenuSupportFunctionsWanted.lotterySimplex` is compact: it is
Mathlib's `stdSimplex ℝ Z`. -/
private theorem isCompact_lotterySimplex (Z : Type*) [Fintype Z] :
    IsCompact (lotterySimplex Z) :=
  isCompact_stdSimplex ℝ Z

/-- A closed menu inside the lottery simplex
`MathlibExt.Economics.MenuSupportFunctionsWanted.lotterySimplex` is compact. -/
private theorem isCompact_of_isClosed_subset_simplex {Z : Type*} [Fintype Z]
    {S : Set (Z → ℝ)} (hclosed : IsClosed S) (hsub : S ⊆ lotterySimplex Z) :
    IsCompact S :=
  (isCompact_lotterySimplex Z).of_isClosed_subset hclosed hsub

/-- Attainment for the support function
`MathlibExt.Economics.MenuSupportFunctionsWanted.supportFunction` over a nonempty compact
menu: the supremum is the value at a maximizer, and every value is bounded by it. The
maximizer comes from the extreme value theorem; the supremum equation holds because the
image has a greatest element. -/
private theorem supportFunction_attained {Z : Type*} [Fintype Z] {S : Set (Z → ℝ)}
    (hne : S.Nonempty) (hc : IsCompact S) (u : Z → ℝ) :
    ∃ a ∈ S, supportFunction Z S u = ∑ z, u z * a z ∧
      ∀ x ∈ S, ∑ z, u z * x z ≤ supportFunction Z S u := by
  obtain ⟨a, haS, hmax⟩ := hc.exists_isMaxOn hne (continuous_dot Z u).continuousOn
  have hle : ∀ x ∈ S, (∑ z, u z * x z) ≤ ∑ z, u z * a z :=
    fun x hx => isMaxOn_iff.mp hmax x hx
  have hgreat : IsGreatest ((fun p => ∑ z, u z * p z) '' S) (∑ z, u z * a z) := by
    refine ⟨⟨a, haS, rfl⟩, ?_⟩
    rintro y ⟨x, hxS, rfl⟩
    exact hle x hxS
  have heq : supportFunction Z S u = ∑ z, u z * a z := hgreat.csSup_eq
  refine ⟨a, haS, heq, fun x hx => ?_⟩
  rw [heq]
  exact hle x hx

/-- The dot product against a lottery is `1`-Lipschitz for the `ℓ¹` norm on coordinates:
for `p` in the lottery simplex
`MathlibExt.Economics.MenuSupportFunctionsWanted.lotterySimplex`, the change in `u · p` is
bounded by the sum of the coordinate changes, since each coordinate of `p` lies in
`[0, 1]`. -/
private theorem abs_dot_sub_le {Z : Type*} [Fintype Z] {p : Z → ℝ}
    (hp : p ∈ lotterySimplex Z) (u v : Z → ℝ) :
    |∑ z, u z * p z - ∑ z, v z * p z| ≤ ∑ z, |u z - v z| := by
  have hple : ∀ z, p z ≤ 1 := fun z =>
    hp.2 ▸ Finset.single_le_sum (fun w _ => hp.1 w) (Finset.mem_univ z)
  rw [← Finset.sum_sub_distrib]
  calc |∑ z, (u z * p z - v z * p z)|
      ≤ ∑ z, |u z * p z - v z * p z| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z, |u z - v z| := by
        refine Finset.sum_le_sum fun z _ => ?_
        have h : u z * p z - v z * p z = (u z - v z) * p z := by ring
        rw [h, abs_mul, abs_of_nonneg (hp.1 z)]
        calc |u z - v z| * p z ≤ |u z - v z| * 1 :=
              mul_le_mul_of_nonneg_left (hple z) (abs_nonneg _)
          _ = |u z - v z| := mul_one _

/-- The support function
`MathlibExt.Economics.MenuSupportFunctionsWanted.supportFunction` over a nonempty compact
menu in the simplex is controlled by the coordinate deviation: both one-sided differences
are bounded by comparing with the maximizer on each side. -/
private theorem abs_supportFunction_sub_le {Z : Type*} [Fintype Z] {S : Set (Z → ℝ)}
    (hne : S.Nonempty) (hc : IsCompact S) (hsub : S ⊆ lotterySimplex Z)
    (u v : Z → ℝ) :
    |supportFunction Z S u - supportFunction Z S v| ≤ ∑ z, |u z - v z| := by
  obtain ⟨a, haS, hau, hleu⟩ := supportFunction_attained hne hc u
  obtain ⟨b, hbS, hbv, hlev⟩ := supportFunction_attained hne hc v
  have e1 : supportFunction Z S u - supportFunction Z S v ≤ ∑ z, |u z - v z| := by
    have h : ∑ z, v z * a z ≤ ∑ z, v z * b z := by
      have h' := hlev a haS
      rwa [hbv] at h'
    have h2 := abs_dot_sub_le (hsub haS) u v
    rw [hau, hbv]
    calc ∑ z, u z * a z - ∑ z, v z * b z
        ≤ ∑ z, u z * a z - ∑ z, v z * a z := sub_le_sub_left h _
      _ ≤ |∑ z, u z * a z - ∑ z, v z * a z| := le_abs_self _
      _ ≤ ∑ z, |u z - v z| := h2
  have e2 : supportFunction Z S v - supportFunction Z S u ≤ ∑ z, |u z - v z| := by
    have h : ∑ z, u z * b z ≤ ∑ z, u z * a z := by
      have h' := hleu b hbS
      rwa [hau] at h'
    have hcomm : (∑ z, |v z - u z|) = ∑ z, |u z - v z| :=
      Finset.sum_congr rfl fun z _ => abs_sub_comm _ _
    have h2 : |∑ z, v z * b z - ∑ z, u z * b z| ≤ ∑ z, |u z - v z| := by
      have h3 := abs_dot_sub_le (hsub hbS) v u
      rwa [hcomm] at h3
    rw [hbv, hau]
    calc ∑ z, v z * b z - ∑ z, u z * a z
        ≤ ∑ z, v z * b z - ∑ z, u z * b z := sub_le_sub_left h _
      _ ≤ |∑ z, v z * b z - ∑ z, u z * b z| := le_abs_self _
      _ ≤ ∑ z, |u z - v z| := h2
  rw [abs_le]
  refine ⟨?_, e1⟩
  linarith [e2]

/-- The support function
`MathlibExt.Economics.MenuSupportFunctionsWanted.supportFunction` over a nonempty compact
menu in the simplex is continuous: the support values converge by the squeeze lemma applied
to the coordinate-deviation bound. -/
private theorem continuous_supportFunction {Z : Type*} [Fintype Z] {S : Set (Z → ℝ)}
    (hne : S.Nonempty) (hc : IsCompact S) (hsub : S ⊆ lotterySimplex Z) :
    Continuous (supportFunction Z S) := by
  rw [continuous_iff_continuousAt]
  intro v
  refine tendsto_iff_dist_tendsto_zero.mpr ?_
  have hbound : ∀ w : Z → ℝ, dist (supportFunction Z S w) (supportFunction Z S v)
      ≤ ∑ z, |w z - v z| := by
    intro w
    rw [Real.dist_eq]
    exact abs_supportFunction_sub_le hne hc hsub w v
  have hlim : Filter.Tendsto (fun w : Z → ℝ => ∑ z, |w z - v z|) (nhds v) (nhds 0) := by
    have hcont : Continuous (fun w : Z → ℝ => ∑ z, |w z - v z|) :=
      continuous_finsetSum _ fun z _ => ((continuous_apply z).sub continuous_const).abs
    have h0 : (∑ z, |v z - v z|) = 0 := by simp
    simpa [h0] using hcont.tendsto v
  have hnn : ∀ w : Z → ℝ, 0 ≤ dist (supportFunction Z S w) (supportFunction Z S v) :=
    fun w => dist_nonneg
  exact squeeze_zero hnn hbound hlim

/-- The support function
`MathlibExt.Economics.MenuSupportFunctionsWanted.supportFunction` linearizes over the
mixture `MathlibExt.Economics.MenuSupportFunctionsWanted.menuMixture` of two nonempty
compact menus, for `lam ∈ [0, 1]`: the maximum splits as the combination of the two
attained maxima, since both weights are nonnegative. -/
private theorem supportFunction_menuMixture {Z : Type*} [Fintype Z]
    {A B : Set (Z → ℝ)} (hneA : A.Nonempty) (hcA : IsCompact A)
    (hneB : B.Nonempty) (hcB : IsCompact B)
    (lam : ℝ) (hlam : lam ∈ Set.Icc 0 1) (u : Z → ℝ) :
    supportFunction Z (menuMixture Z A B lam) u =
      lam * supportFunction Z A u + (1 - lam) * supportFunction Z B u := by
  obtain ⟨a₀, ha₀, hau, hleA⟩ := supportFunction_attained hneA hcA u
  obtain ⟨b₀, hb₀, hbu, hleB⟩ := supportFunction_attained hneB hcB u
  have hlam0 : 0 ≤ lam := hlam.1
  have hlam1 : 0 ≤ 1 - lam := by
    have h := hlam.2
    linarith
  have hsplit : ∀ a b : Z → ℝ, (∑ z, u z * (lam * a z + (1 - lam) * b z))
      = lam * (∑ z, u z * a z) + (1 - lam) * (∑ z, u z * b z) := by
    intro a b
    have hterm : ∀ z, u z * (lam * a z + (1 - lam) * b z)
        = lam * (u z * a z) + (1 - lam) * (u z * b z) := fun z => by ring
    simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hp₀mem : (fun z => lam * a₀ z + (1 - lam) * b₀ z)
      ∈ menuMixture Z A B lam :=
    ⟨a₀, ha₀, b₀, hb₀, rfl⟩
  have hdot : ∑ z, u z * (lam * a₀ z + (1 - lam) * b₀ z)
      = lam * supportFunction Z A u + (1 - lam) * supportFunction Z B u := by
    rw [hsplit, hau, hbu]
  have hgreat : IsGreatest ((fun p => ∑ z, u z * p z) '' menuMixture Z A B lam)
      (lam * supportFunction Z A u + (1 - lam) * supportFunction Z B u) := by
    refine ⟨⟨_, hp₀mem, hdot⟩, ?_⟩
    rintro y ⟨p, hp, rfl⟩
    obtain ⟨a, haA, b, hbB, rfl⟩ := hp
    simp only [hsplit]
    exact add_le_add (mul_le_mul_of_nonneg_left (hleA a haA) hlam0)
      (mul_le_mul_of_nonneg_left (hleB b hbB) hlam1)
  exact hgreat.csSup_eq

/-- The support function
`MathlibExt.Economics.MenuSupportFunctionsWanted.supportFunction` over a union of two
nonempty compact menus is the pointwise maximum of the two support functions: the larger
of the two maximizers attains the maximum. -/
private theorem supportFunction_union {Z : Type*} [Fintype Z]
    {A B : Set (Z → ℝ)} (hneA : A.Nonempty) (hcA : IsCompact A)
    (hneB : B.Nonempty) (hcB : IsCompact B) (u : Z → ℝ) :
    supportFunction Z (A ∪ B) u
      = max (supportFunction Z A u) (supportFunction Z B u) := by
  obtain ⟨a, haA, hau, hleA⟩ := supportFunction_attained hneA hcA u
  obtain ⟨b, hbB, hbu, hleB⟩ := supportFunction_attained hneB hcB u
  have hgreat : IsGreatest ((fun p => ∑ z, u z * p z) '' (A ∪ B))
      (max (supportFunction Z A u) (supportFunction Z B u)) := by
    refine ⟨?_, ?_⟩
    · rcases le_total (supportFunction Z A u) (supportFunction Z B u) with h | h
      · rw [max_eq_right h]
        exact ⟨b, Set.mem_union_right A hbB, hbu.symm⟩
      · rw [max_eq_left h]
        exact ⟨a, Set.mem_union_left B haA, hau.symm⟩
    · rintro y ⟨p, hp, rfl⟩
      rcases hp with hpA | hpB
      · exact le_trans (hleA p hpA) (le_max_left _ _)
      · exact le_trans (hleB p hpB) (le_max_right _ _)
  exact hgreat.csSup_eq

/-- The support function
`MathlibExt.Economics.MenuSupportFunctionsWanted.supportFunction` over a singleton menu
evaluates the dot product. -/
private theorem supportFunction_singleton {Z : Type*} [Fintype Z] (u p : Z → ℝ) :
    supportFunction Z {p} u = ∑ z, u z * p z := by
  simp only [supportFunction, Set.image_singleton, csSup_singleton]

/-- Every vector in the tangent sphere
`MathlibExt.Economics.MenuSupportFunctionsWanted.tangentSphere` is orthogonal to the
uniform lottery `MathlibExt.Economics.MenuSupportFunctionsWanted.uniformLottery`, since its
coordinates sum to zero. -/
private theorem dot_uniformLottery_eq_zero {Z : Type*} [Fintype Z]
    (u : Z → ℝ) (hu : u ∈ tangentSphere Z) :
    ∑ z, u z * uniformLottery Z z = 0 := by
  have hsum : ∑ z, u z = 0 := hu.1
  have hunif : ∀ z, uniformLottery Z z = 1 / (Fintype.card Z : ℝ) := fun z => rfl
  simp only [hunif, ← Finset.sum_mul, hsum, zero_mul]

/-- The support function
`MathlibExt.Economics.MenuSupportFunctionsWanted.supportFunction` over the `ε`-ball around
the uniform lottery `MathlibExt.Economics.MenuSupportFunctionsWanted.uniformLottery` in the
simplex is the constant `ε` for `0 ≤ ε ≤ 1 / |Z|`: the upper bound is Cauchy–Schwarz with
the unit vector `u`, and the bound is attained at `p* + ε • u`, which stays in the simplex
because each coordinate of `u` is at most `1` in absolute value. -/
private theorem supportFunction_ball {Z : Type*} [Fintype Z]
    (hcard : 2 ≤ Fintype.card Z) (u : Z → ℝ) (hu : u ∈ tangentSphere Z)
    (eps : ℝ) (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1 / (Fintype.card Z : ℝ)) :
    supportFunction Z {p ∈ lotterySimplex Z |
      Real.sqrt (∑ z, (p z - uniformLottery Z z) ^ 2) ≤ eps} u = eps := by
  have hco : 0 < (Fintype.card Z : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) hcard)
  have hc0 : (Fintype.card Z : ℝ) ≠ 0 := ne_of_gt hco
  have hu0 : ∑ z, u z = 0 := hu.1
  have hu1 : ∑ z, u z ^ 2 = 1 := hu.2
  have hunif : ∀ z, uniformLottery Z z = 1 / (Fintype.card Z : ℝ) := fun z => rfl
  have hdot0 : ∑ z, u z * uniformLottery Z z = 0 :=
    dot_uniformLottery_eq_zero u hu
  have habs : ∀ z, |u z| ≤ 1 := by
    intro z
    have hle : (u z) ^ 2 ≤ 1 := by
      calc (u z) ^ 2 ≤ ∑ w, u w ^ 2 :=
            Finset.single_le_sum (fun w _ => sq_nonneg _) (Finset.mem_univ z)
        _ = 1 := hu1
    have hle2 : (u z) ^ 2 ≤ 1 ^ 2 := by
      rwa [one_pow]
    exact abs_le_of_sq_le_sq hle2 zero_le_one
  set p₀ : Z → ℝ := (fun z => uniformLottery Z z + eps * u z) with hp₀
  have hp₀Δ : p₀ ∈ lotterySimplex Z := by
    refine ⟨?_, ?_⟩
    · intro z
      have hlo : -1 ≤ u z := neg_le_of_abs_le (habs z)
      have hmul : eps * (-1) ≤ eps * u z := mul_le_mul_of_nonneg_left hlo heps0
      have e : p₀ z = 1 / (Fintype.card Z : ℝ) + eps * u z := by
        simp only [hp₀, hunif]
      rw [e]
      linarith [heps1]
    · have hsumterm : ∀ z, p₀ z = uniformLottery Z z + eps * u z := by
        intro z
        simp only [hp₀]
      simp only [hsumterm, Finset.sum_add_distrib, ← Finset.mul_sum, hu0, mul_zero,
        add_zero, hunif, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_one_div_cancel hc0
  have hnorm : Real.sqrt (∑ z, (p₀ z - uniformLottery Z z) ^ 2) = eps := by
    have hterm : ∀ z, (p₀ z - uniformLottery Z z) ^ 2 = eps ^ 2 * (u z) ^ 2 := by
      intro z
      have e : p₀ z - uniformLottery Z z = eps * u z := by
        simp only [hp₀]
        ring
      rw [e]
      ring
    simp only [hterm, ← Finset.mul_sum, hu1, mul_one]
    exact Real.sqrt_sq heps0
  have hval : ∑ z, u z * p₀ z = eps := by
    have hterm : ∀ z, u z * p₀ z = u z * uniformLottery Z z + eps * (u z) ^ 2 := by
      intro z
      simp only [hp₀]
      ring
    simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hdot0, hu1, zero_add,
      mul_one]
  have hp₀mem : p₀ ∈ {p ∈ lotterySimplex Z |
      Real.sqrt (∑ z, (p z - uniformLottery Z z) ^ 2) ≤ eps} :=
    ⟨hp₀Δ, hnorm.le⟩
  have hub : ∀ p ∈ {p ∈ lotterySimplex Z |
      Real.sqrt (∑ z, (p z - uniformLottery Z z) ^ 2) ≤ eps},
      ∑ z, u z * p z ≤ eps := by
    intro p hp
    obtain ⟨-, hpnorm⟩ := hp
    have hdecomp : ∑ z, u z * p z = ∑ z, u z * (p z - uniformLottery Z z) := by
      have hterm : ∀ z, u z * (p z - uniformLottery Z z)
          = u z * p z - u z * uniformLottery Z z := fun z => by ring
      simp only [hterm, Finset.sum_sub_distrib, hdot0, sub_zero]
    have hcs : (∑ z, u z * (p z - uniformLottery Z z)) ^ 2
        ≤ (∑ z, (u z) ^ 2) * ∑ z, (p z - uniformLottery Z z) ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    rw [hu1, one_mul] at hcs
    have hsq : ∑ z, (p z - uniformLottery Z z) ^ 2 ≤ eps ^ 2 := by
      have hnn : 0 ≤ Real.sqrt (∑ z, (p z - uniformLottery Z z) ^ 2) :=
        Real.sqrt_nonneg _
      have h := pow_le_pow_left₀ hnn hpnorm 2
      rwa [Real.sq_sqrt (Finset.sum_nonneg (fun z _ => sq_nonneg _))] at h
    have hle : (∑ z, u z * p z) ^ 2 ≤ eps ^ 2 := by
      rw [hdecomp]
      exact le_trans hcs hsq
    have habs' : |∑ z, u z * p z| ≤ eps := abs_le_of_sq_le_sq hle heps0
    exact le_trans (le_abs_self _) habs'
  have hgreat : IsGreatest ((fun p => ∑ z, u z * p z) ''
      {p ∈ lotterySimplex Z |
        Real.sqrt (∑ z, (p z - uniformLottery Z z) ^ 2) ≤ eps}) eps := by
    refine ⟨⟨p₀, hp₀mem, hval⟩, ?_⟩
    rintro y ⟨p, hp, rfl⟩
    exact hub p hp
  exact hgreat.csSup_eq

/-- **Support functions of menus.** Let `Z` be a finite set with `|Z| ≥ 2`,
`lotterySimplex Z` the probability simplex `Δ(Z)`, `tangentSphere Z` the set
`U = {u : ∑ u = 0 ∧ ∑ u ^ 2 = 1}`, `supportFunction Z A u = max_{p ∈ A} u · p`
(formalized as the `sSup` of the values on `A`; attainment is stated),
`menuMixture Z A B lam` the Minkowski mixture `λA + (1-λ)B`, and
`uniformLottery Z` the uniform lottery `p*`. For nonempty closed menus
`A, B ⊆ Δ(Z)`, `lam ∈ [0, 1]` and `u ∈ U`: the maximum over each menu is
attained and the support function is continuous on `U`; the mixture linearizes
the support function when both menus are convex; the union takes the pointwise
maximum; singletons evaluate the dot product (hence `σ_{p*} = 0`); and the
`ε`-ball around `p*` in `Δ(Z)` (Euclidean norm, as `Real.sqrt` of the sum of
squares) has constant support value `ε` for `0 ≤ ε ≤ 1 / |Z|`.

Source: T. Sarver, "Anticipating regret: why fewer options may be better",
_Econometrica_ 76(2) (2008), 263–305,
https://doi.org/10.1111/j.1468-0262.2008.00834.x, Appendix A, Lemma 6 (p. 289).
Part 1 is Lemma 6, part 2 (cited by Sarver to Rockafellar (1970) and Schneider
(1993, Theorem 1.7.5)); part 2 is used by Sarver in Appendix C.4. -/
theorem menuSupportFunctions_mixture_union_singleton_ball
    (Z : Type*) [Fintype Z]
    (hcard : 2 ≤ Fintype.card Z)
    (A B : Set (Z → ℝ))
    (hA_nonempty : A.Nonempty)
    (hA_closed : IsClosed A)
    (hA_sub : A ⊆ lotterySimplex Z)
    (hB_nonempty : B.Nonempty)
    (hB_closed : IsClosed B)
    (hB_sub : B ⊆ lotterySimplex Z)
    (lam : ℝ) (hlam : lam ∈ Set.Icc 0 1)
    (u : Z → ℝ) (hu : u ∈ tangentSphere Z) :
    (∃ a ∈ A, supportFunction Z A u = ∑ z, u z * a z) ∧
    (∃ b ∈ B, supportFunction Z B u = ∑ z, u z * b z) ∧
    ContinuousOn (supportFunction Z A) (tangentSphere Z) ∧
    ContinuousOn (supportFunction Z B) (tangentSphere Z) ∧
    (Convex ℝ A → Convex ℝ B →
      supportFunction Z (menuMixture Z A B lam) u =
        lam * supportFunction Z A u + (1 - lam) * supportFunction Z B u) ∧
    (supportFunction Z (A ∪ B) u =
      max (supportFunction Z A u) (supportFunction Z B u)) ∧
    (∀ p ∈ lotterySimplex Z, supportFunction Z {p} u = ∑ z, u z * p z) ∧
    (supportFunction Z {uniformLottery Z} u = 0) ∧
    (∀ eps : ℝ, 0 ≤ eps → eps ≤ 1 / (Fintype.card Z : ℝ) →
      supportFunction Z {p ∈ lotterySimplex Z |
        Real.sqrt (∑ z, (p z - uniformLottery Z z) ^ 2) ≤ eps} u = eps) := by
  have hcA : IsCompact A := isCompact_of_isClosed_subset_simplex hA_closed hA_sub
  have hcB : IsCompact B := isCompact_of_isClosed_subset_simplex hB_closed hB_sub
  obtain ⟨a, haA, hau, -⟩ := supportFunction_attained hA_nonempty hcA u
  obtain ⟨b, hbB, hbu, -⟩ := supportFunction_attained hB_nonempty hcB u
  refine ⟨⟨a, haA, hau⟩, ⟨b, hbB, hbu⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (continuous_supportFunction hA_nonempty hcA hA_sub).continuousOn
  · exact (continuous_supportFunction hB_nonempty hcB hB_sub).continuousOn
  · intro _ _
    exact supportFunction_menuMixture hA_nonempty hcA hB_nonempty hcB lam hlam u
  · exact supportFunction_union hA_nonempty hcA hB_nonempty hcB u
  · intro p _
    exact supportFunction_singleton u p
  · rw [supportFunction_singleton, dot_uniformLottery_eq_zero u hu]
  · intro eps heps0 heps1
    exact supportFunction_ball hcard u hu eps heps0 heps1

end MathlibExt.Economics.MenuSupportFunctionsWanted

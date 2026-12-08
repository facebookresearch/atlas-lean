/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.StrategicGame
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Order.Filter.Extr
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Global and domestic social costs of carbon

Countries `i` emit `x i` and get the benefit `B i (x i)`. Global emissions `X = ∑ᵢ x i` cause
country `i` the damage `α i * X`. The domestic social cost of carbon of country `i` is `α i`, and
the global social cost of carbon is `A = ∑ᵢ α i`. Aggregate surplus is `∑ᵢ B i (x i) - A * X`, and
country `i`'s net benefit is `B i (x i) - α i * X`.

When every benefit is differentiable with a strictly decreasing derivative on an open interval of
emissions, efficient emissions are those at which every country's marginal benefit equals the
global social cost of carbon, while in the emissions game each country's best response, whatever
the others emit, makes its marginal benefit equal to its domestic social cost of carbon. There is
at most one Nash equilibrium, and with at least two countries and positive damages every country
emits more in it than in any efficient profile.

## Main definitions

* `globalSocialCostOfCarbon α`: the global social cost of carbon `∑ᵢ α i`.
* `surplus B α x`: aggregate surplus.
* `netBenefit B α i x`: country `i`'s net benefit.
* `emissionsGame B α U hU`: the game in which country `i` chooses its emissions in `U i`.

## Main results

* `efficient_and_nash_emissions`: efficiency, best responses and the Nash equilibrium, and
  over-emission in the Nash equilibrium.

## References

* M. J. Kotchen, "Which social cost of carbon? A theoretical perspective", *Journal of the
  Association of Environmental and Resource Economists* 5(3):673–694, 2018 (the version read: the
  published article, on the author's page), Sections 1 and 2.
-/

@[expose] public section

open Set MathlibExt.GameTheory

namespace MathlibExt.Economics.SocialCostOfCarbon

variable {ι : Type*} [Fintype ι]

/-- **Global social cost of carbon.** For marginal damages `α i` of global emissions to the
countries `i`, the global social cost of carbon is `A = ∑ᵢ α i`; the domestic social cost of
carbon of country `i` is `α i` itself.

Source: M. J. Kotchen, "Which social cost of carbon? A theoretical perspective", *Journal of the
Association of Environmental and Resource Economists* 5(3):673–694, 2018 (the version read: the
published article, on the author's page), Section 1, Definitions 1 and 2. -/
def globalSocialCostOfCarbon (α : ι → ℝ) : ℝ :=
  ∑ i, α i

/-- **Aggregate surplus of emissions.** For benefits `B i` of emissions and marginal damages
`α i`, the aggregate surplus of the emissions `x` is `∑ᵢ B i (x i) - A * X`, where
`A = ∑ᵢ α i` is the global social cost of carbon and `X = ∑ᵢ x i` the global emissions.

Source: M. J. Kotchen, "Which social cost of carbon? A theoretical perspective", *Journal of the
Association of Environmental and Resource Economists* 5(3):673–694, 2018 (the version read: the
published article, on the author's page), Section 2, the objective of problem (1), written there
in the shadow values `sᵢ` with `xᵢ = xᵢ(sᵢ)`. -/
def surplus (B : ι → ℝ → ℝ) (α : ι → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, B i (x i) - globalSocialCostOfCarbon α * ∑ i, x i

/-- **Net benefit of a country.** For benefits `B j` of emissions and marginal damages `α j`, the
net benefit of country `i` at the emissions `x` is `B i (x i) - α i * X`, where `X = ∑ⱼ x j` is
the global emissions.

Source: M. J. Kotchen, "Which social cost of carbon? A theoretical perspective", *Journal of the
Association of Environmental and Resource Economists* 5(3):673–694, 2018 (the version read: the
published article, on the author's page), Section 2, the objective of problem (3), written there
in the shadow value `sᵢ` with `xᵢ = xᵢ(sᵢ)`, and Section 3, which writes its values at the Nash
and the efficient emissions as `v̂ᵢ` and `vᵢ*`. -/
def netBenefit (B : ι → ℝ → ℝ) (α : ι → ℝ) (i : ι) (x : ι → ℝ) : ℝ :=
  B i (x i) - α i * ∑ j, x j

/-- **Emissions game.** Each country `i` chooses its emissions in a nonempty set `U i` of real
numbers, and its payoff is its net benefit `B i (x i) - α i * X`, where `X` is the global
emissions.

Source: introduced here, for the Nash problem (3) of M. J. Kotchen, "Which social cost of carbon?
A theoretical perspective", *Journal of the Association of Environmental and Resource
Economists* 5(3):673–694, 2018 (the version read: the published article, on the author's page),
Section 2, which is stated there with each country choosing a shadow value `sᵢ` on emissions, with
emissions `xᵢ(sᵢ)`, and taking the others' emissions as given. -/
def emissionsGame (B : ι → ℝ → ℝ) (α : ι → ℝ) (U : ι → Set ℝ) (hU : ∀ i, (U i).Nonempty) :
    StrategicGame ι (fun i => U i) where
  payoff i σ := netBenefit B α i fun j => σ j
  strategy_nonempty i := (hU i).to_subtype

/-- Where `g` is differentiable with a strictly decreasing derivative on an interval `U`, a point
`t` of `U` with `g' t = c` strictly maximizes `g y - c * y` on `U`. -/
private theorem sub_mul_lt_of_deriv_eq {g : ℝ → ℝ} {U : Set ℝ} (hUc : Convex ℝ U)
    (hg : DifferentiableOn ℝ g U) (hg' : StrictAntiOn (deriv g) U) {t c : ℝ} (ht : t ∈ U)
    (hc : deriv g t = c) {y : ℝ} (hy : y ∈ U) (hne : y ≠ t) : g y - c * y < g t - c * t := by
  have hoc := hUc.ordConnected
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub := hoc.out hy ht
    obtain ⟨ξ, hξ, hd⟩ := exists_deriv_eq_slope g hlt (hg.continuousOn.mono hsub)
      (hg.mono (Ioo_subset_Icc_self.trans hsub))
    have hξU : ξ ∈ U := hsub (Ioo_subset_Icc_self hξ)
    have hlt' : c < deriv g ξ := hc ▸ hg' hξU ht hξ.2
    rw [hd, lt_div_iff₀ (sub_pos.mpr hlt)] at hlt'
    linarith
  · have hsub := hoc.out ht hy
    obtain ⟨ξ, hξ, hd⟩ := exists_deriv_eq_slope g hgt (hg.continuousOn.mono hsub)
      (hg.mono (Ioo_subset_Icc_self.trans hsub))
    have hξU : ξ ∈ U := hsub (Ioo_subset_Icc_self hξ)
    have hlt' : deriv g ξ < c := hc ▸ hg' ht hξU hξ.1
    rw [hd, div_lt_iff₀ (sub_pos.mpr hgt)] at hlt'
    linarith

/-- Where `g` is differentiable with a strictly decreasing derivative on an open interval `U`, a
point `t` of `U` maximizes `g y - c * y` on `U` exactly when `g' t = c`. -/
private theorem forall_sub_mul_le_iff {g : ℝ → ℝ} {U : Set ℝ} (hUo : IsOpen U)
    (hUc : Convex ℝ U) (hg : DifferentiableOn ℝ g U) (hg' : StrictAntiOn (deriv g) U)
    {t c : ℝ} (ht : t ∈ U) : (∀ y ∈ U, g y - c * y ≤ g t - c * t) ↔ deriv g t = c := by
  constructor
  · intro h
    have hmax : IsLocalMax (fun y => g y - c * y) t :=
      Filter.mem_of_superset (hUo.mem_nhds ht) h
    have hd : HasDerivAt (fun y => g y - c * y) (deriv g t - c * 1) t :=
      ((hg t ht).differentiableAt (hUo.mem_nhds ht)).hasDerivAt.sub
        ((hasDerivAt_id t).const_mul c)
    have h0 := hmax.hasDerivAt_eq_zero hd
    linarith
  · intro hc y hy
    rcases eq_or_ne y t with rfl | hne
    · exact le_rfl
    · exact (sub_mul_lt_of_deriv_eq hUc hg hg' ht hc hy hne).le

/-- Changing one coordinate of `x` changes a sum of coordinatewise terms by the change in that
coordinate's term. -/
private theorem sum_update_sub [DecidableEq ι] {S : ι → Type*} (f : ∀ i, S i → ℝ)
    (x : ∀ i, S i) (i : ι) (y : S i) :
    ∑ j, f j (Function.update x i y j) - ∑ j, f j (x j) = f i y - f i (x i) := by
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Function.update_of_ne hj]
  · simp

private theorem surplus_eq (B : ι → ℝ → ℝ) (α : ι → ℝ) (x : ι → ℝ) :
    surplus B α x = ∑ i, (B i (x i) - globalSocialCostOfCarbon α * x i) := by
  rw [surplus, Finset.sum_sub_distrib, Finset.mul_sum]

private theorem isMaxOn_surplus_iff {B : ι → ℝ → ℝ} {α : ι → ℝ} {U : ι → Set ℝ}
    (hUo : ∀ i, IsOpen (U i)) (hUc : ∀ i, Convex ℝ (U i))
    (hB : ∀ i, DifferentiableOn ℝ (B i) (U i)) (hB' : ∀ i, StrictAntiOn (deriv (B i)) (U i))
    {x : ι → ℝ} (hx : x ∈ univ.pi U) :
    IsMaxOn (surplus B α) (univ.pi U) x ↔ ∀ i, deriv (B i) (x i) = globalSocialCostOfCarbon α := by
  classical
  set A := globalSocialCostOfCarbon α
  have hx' : ∀ i, x i ∈ U i := fun i => hx i (mem_univ i)
  constructor
  · intro hmax i
    refine (forall_sub_mul_le_iff (hUo i) (hUc i) (hB i) (hB' i) (hx' i)).1 fun y hy => ?_
    have hmem : Function.update x i y ∈ univ.pi U := by
      intro j _
      rcases eq_or_ne j i with rfl | hj
      · simpa using hy
      · simpa [Function.update_of_ne hj] using hx' j
    have hle : surplus B α (Function.update x i y) ≤ surplus B α x := hmax hmem
    rw [surplus_eq, surplus_eq] at hle
    have hd := sum_update_sub (fun j (t : ℝ) => B j t - A * t) x i y
    linarith
  · intro hfoc z hz
    have hz' : ∀ i, z i ∈ U i := fun i => hz i (mem_univ i)
    change surplus B α z ≤ surplus B α x
    rw [surplus_eq, surplus_eq]
    exact Finset.sum_le_sum fun i _ =>
      (forall_sub_mul_le_iff (hUo i) (hUc i) (hB i) (hB' i) (hx' i)).2 (hfoc i) (z i) (hz' i)

private theorem isBestResponse_iff [DecidableEq ι] {B : ι → ℝ → ℝ} {α : ι → ℝ}
    {U : ι → Set ℝ} (hUo : ∀ i, IsOpen (U i)) (hUc : ∀ i, Convex ℝ (U i))
    (hUn : ∀ i, (U i).Nonempty) (hB : ∀ i, DifferentiableOn ℝ (B i) (U i))
    (hB' : ∀ i, StrictAntiOn (deriv (B i)) (U i)) (σ : ∀ i, U i) (i : ι) (s : U i) :
    (emissionsGame B α U hUn).IsBestResponse i σ s ↔ deriv (B i) s = α i := by
  rw [← forall_sub_mul_le_iff (hUo i) (hUc i) (hB i) (hB' i) s.2]
  have key (t : U i) : (emissionsGame B α U hUn).payoff i (Function.update σ i t) ≤
      (emissionsGame B α U hUn).payoff i (Function.update σ i s) ↔
      B i t - α i * t ≤ B i s - α i * s := by
    have h := sum_update_sub (fun j (u : U j) => (u : ℝ)) (Function.update σ i s) i t
    simp only [Function.update_idem, Function.update_self] at h
    simp only [emissionsGame, netBenefit, Function.update_self]
    have h' : ∑ j, ((Function.update σ i t j : U j) : ℝ) =
        ∑ j, ((Function.update σ i s j : U j) : ℝ) + (t - s) := by linarith
    rw [h', mul_add, mul_sub]
    constructor <;> intro hle <;> linarith
  constructor
  · intro h y hy
    exact (key ⟨y, hy⟩).1 (h ⟨y, hy⟩)
  · intro h t
    exact (key t).2 (h t t.2)

/-- **Efficient and Nash emissions under global and domestic social costs of carbon.** Let finitely
many countries `i` choose emissions in nonempty open intervals `U i`, let each benefit `B i` be
differentiable on `U i` with a strictly decreasing derivative `B i'` there, and let `α i` be the
marginal damages. Write `A = ∑ᵢ α i` for the global social cost of carbon. Then:

1. *(Efficiency.)* Emissions `x` with `x i ∈ U i` for every `i` maximize the aggregate surplus
   `∑ᵢ B i (x i) - A * ∑ᵢ x i` over all such emissions if and only if `B i' (x i) = A` for every
   `i`.
2. *(Best responses.)* In the emissions game, whose payoffs are the net benefits
   `B i (x i) - α i * ∑ⱼ x j`, emissions `s ∈ U i` are a best response of country `i` to a profile
   `σ` if and only if `B i' s = α i`, whatever the other countries' emissions in `σ` are.
3. *(Nash equilibrium.)* A profile `σ` is a Nash equilibrium of the emissions game if and only if
   `B i' (σ i) = α i` for every `i`, and the game has at most one Nash equilibrium.
4. *(Over-emission.)* If there are at least two countries and every `α i > 0`, then for efficient
   emissions `x` as in part 1 and a Nash equilibrium `σ`, every country emits more in the
   equilibrium, `x i < σ i`, and so global emissions are larger, `∑ᵢ x i < ∑ᵢ σ i`.

Source's version: there are `n ≥ 2` countries with `αᵢ > 0`, and the benefits satisfy `Bᵢ' > 0`,
which is not used here, and `Bᵢ'' < 0`, which makes `Bᵢ'` strictly decreasing. Interior solutions
are assumed, and each country chooses a shadow value `sᵢ` on emissions, with emissions `xᵢ(sᵢ)`
given by `Bᵢ'(xᵢ(sᵢ)) = sᵢ`; here emissions are chosen directly in open intervals, where every
maximizer is interior. The source states the conditions `Bᵢ'(xᵢ*) = A` and `Bᵢ'(x̂ᵢ) = αᵢ` as
the ones that define the efficient emissions and the unique solution of each country's problem,
and part 4 from `A > αᵢ` and the strictly decreasing demand `xᵢ(s)`.

Source: M. J. Kotchen, "Which social cost of carbon? A theoretical perspective", *Journal of the
Association of Environmental and Resource Economists* 5(3):673–694, 2018 (the version read: the
published article, on the author's page), Section 1 and Section 2, equations (1)–(4) and
footnote 7, which notes that the equilibrium emissions do not depend on the other countries'
emissions because damages are linear. -/
theorem efficient_and_nash_emissions [DecidableEq ι] {B : ι → ℝ → ℝ} {α : ι → ℝ}
    {U : ι → Set ℝ} (hUo : ∀ i, IsOpen (U i)) (hUc : ∀ i, Convex ℝ (U i))
    (hUn : ∀ i, (U i).Nonempty) (hB : ∀ i, DifferentiableOn ℝ (B i) (U i))
    (hB' : ∀ i, StrictAntiOn (deriv (B i)) (U i)) :
    (∀ x ∈ univ.pi U, IsMaxOn (surplus B α) (univ.pi U) x ↔
        ∀ i, deriv (B i) (x i) = globalSocialCostOfCarbon α) ∧
    (∀ (σ : ∀ i, U i) (i : ι) (s : U i),
        (emissionsGame B α U hUn).IsBestResponse i σ s ↔ deriv (B i) s = α i) ∧
    ((∀ σ : ∀ i, U i, (emissionsGame B α U hUn).IsNash σ ↔ ∀ i, deriv (B i) (σ i) = α i) ∧
      ∀ σ τ : ∀ i, U i, (emissionsGame B α U hUn).IsNash σ →
        (emissionsGame B α U hUn).IsNash τ → σ = τ) ∧
    (Nontrivial ι → (∀ i, 0 < α i) → ∀ x ∈ univ.pi U, ∀ σ : ∀ i, U i,
        IsMaxOn (surplus B α) (univ.pi U) x →
        (emissionsGame B α U hUn).IsNash σ → (∀ i, x i < σ i) ∧ ∑ i, x i < ∑ i, (σ i : ℝ)) := by
  have hbr := isBestResponse_iff (α := α) hUo hUc hUn hB hB'
  have hnash (σ : ∀ i, U i) :
      (emissionsGame B α U hUn).IsNash σ ↔ ∀ i, deriv (B i) (σ i) = α i :=
    forall_congr' fun i => hbr σ i (σ i)
  refine ⟨fun x hx => isMaxOn_surplus_iff hUo hUc hB hB' hx, hbr, ⟨hnash, ?_⟩, ?_⟩
  · intro σ τ hσ hτ
    funext i
    exact Subtype.ext ((hB' i).injOn (σ i).2 (τ i).2
      (((hnash σ).1 hσ i).trans ((hnash τ).1 hτ i).symm))
  · intro hnt hα x hx σ hmax hσ
    have hx' : ∀ i, x i ∈ U i := fun i => hx i (mem_univ i)
    have hfoc := (isMaxOn_surplus_iff hUo hUc hB hB' hx).1 hmax
    have hlt (i : ι) : x i < σ i := by
      have hA : α i < globalSocialCostOfCarbon α := by
        classical
        obtain ⟨j, hj⟩ := exists_ne i
        rw [globalSocialCostOfCarbon, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hpos : 0 < ∑ k ∈ Finset.univ.erase i, α k :=
          Finset.sum_pos (fun k _ => hα k) ⟨j, Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩⟩
        linarith
      have hd : deriv (B i) (σ i) < deriv (B i) (x i) := by
        rw [(hnash σ).1 hσ i, hfoc i]
        exact hA
      exact ((hB' i).lt_iff_gt (σ i).2 (hx' i)).1 hd
    exact ⟨hlt, Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hlt i⟩

end MathlibExt.Economics.SocialCostOfCarbon

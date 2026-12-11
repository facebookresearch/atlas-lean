/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Externalities.SocialCostOfCarbon
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The preferred social cost of carbon

In Kotchen's model of global and domestic social costs of carbon, suppose that all countries
internalize a uniform minimum shadow value $s$ on emissions; country $j$ then emits its emissions
demand at $\max(s, \alpha_j)$. Country $i$'s preferred social cost of carbon maximizes its net
benefit $B_i(x_i(s)) - \alpha_i \sum_j x_j(s)$ over $s$. At an interior maximizer $\tilde s$ it
exceeds the domestic social cost of carbon $\alpha_i$ when the other countries' emissions respond,
$\sum_{j \ne i} x_j'(\tilde s) < 0$, it equals the global social cost of carbon for identical
countries, and with linear demands it has an explicit formula.

## Main results

* `preferred_social_cost_of_carbon`: the first-order condition, the comparison with the domestic and
  the global social costs of carbon, and linear demands.

## Implementation notes

`emissionsAtMinimum` gives a country's emissions under a minimum shadow value, from the
emissions demand `emissionsDemand` of `Domains.Economics.Externalities.SocialCostOfCarbon`. The
maximizer is taken to be a local maximizer of the net benefit, at which every country's emissions
are differentiable in the shadow value.

## References

* M. J. Kotchen, *Which social cost of carbon? A theoretical perspective*, Journal of the
  Association of Environmental and Resource Economists 5(3) (2018), 673–694 (the version read: the
  published article, on the author's page): Section 5.1.
-/

@[expose] public section

open Set Filter Topology MathlibExt.Economics.SocialCostOfCarbon

namespace Domains.Economics.Externalities.PreferredSocialCostOfCarbon

variable {ι : Type*} [Fintype ι]

-- The emissions of a country with benefit `B` on `U` and domestic social cost of carbon `α`
-- under a minimum shadow value `s` on emissions that all countries internalize: its emissions
-- demand at `s` when `s ≥ α`, and at `α` otherwise.
@[nolint docBlame]
noncomputable def emissionsAtMinimum (B : ℝ → ℝ) (U : Set ℝ) (α s : ℝ) : ℝ :=
  emissionsDemand B U (max s α)

/-- **The preferred social cost of carbon exceeds the domestic one and equals the global one for
identical countries.** Let countries $j$ choose emissions in open sets $U_j$, let each benefit
$B_j$ be differentiable on $U_j$ with a strictly decreasing derivative $B_j'$ there, and let the
marginal damages of global emissions be $\alpha_j > 0$: country $j$'s domestic social cost of
carbon is $\alpha_j$, and the global social cost of carbon is $A = \sum_j \alpha_j$. Country $j$'s
emissions demand at a shadow value $p$ is a point $x \in U_j$ with $B_j'(x) = p$. Under a minimum
shadow value $s$ on emissions that all countries internalize, country $j$ emits $x_j(s)$, its
emissions demand at $s$ if $s \ge \alpha_j$ and at $\alpha_j$ otherwise. A preferred social cost of
carbon of country $i$ is a shadow value $\tilde s$ that maximizes country $i$'s net benefit
$B_i(x_i(s)) - \alpha_i\sum_j x_j(s)$. Let $\tilde s$ be a local maximizer of that net benefit at
which country $i$'s demand at $\max(\tilde s, \alpha_i)$ exists and every $x_j$ is differentiable,
with $x_i'(\tilde s) < 0$. Then:
1. $B_i'(x_i(\tilde s))\,x_i'(\tilde s) = \alpha_i\sum_j x_j'(\tilde s)$, and
   $B_i'(x_i(\tilde s)) = \alpha_i + \frac{\alpha_i}{x_i'(\tilde s)}\sum_{j \ne i} x_j'(\tilde s)$;
2. if $\sum_{j \ne i} x_j'(\tilde s) < 0$, then $\tilde s > \alpha_i$;
3. if all countries have the same benefit, marginal damage and set of emissions, then
   $\tilde s = A$;
4. if $x_j'(s) = b_j < 0$ for every $j$ and every $s > \alpha_j$, and $\tilde s > \alpha_j$ for
   every $j$, then $\tilde s = \alpha_i + \frac{\alpha_i}{b_i}\sum_{j \ne i} b_j$; with two
   countries $i$ and $j$, if $b_i = b_j$ then $\tilde s < A$ if and only if $\alpha_i < \alpha_j$,
   and $\tilde s > A$ if and only if $\alpha_i > \alpha_j$, and if $\alpha_i = \alpha_j$ then
   $\tilde s < A$ if and only if $b_j/b_i < 1$, and $\tilde s > A$ if and only if $b_j/b_i > 1$;
   and if $\alpha_j/b_j$ is the same for every $j$, then $\tilde s = A$.

The strict decrease of the derivatives $B_j'$ is not used; it is kept because the source's
benefits have $B_j'' < 0$.

Source: derived here, for Definition 3, equations (13)–(15) and footnote 21 of M. J. Kotchen,
"Which social cost of carbon? A theoretical perspective", *Journal of the Association of
Environmental and Resource Economists* 5(3):673–694, 2018 (the version read: the published
article, on the author's page): Section 5 and Section 5.1 (pp. 687–689), which are stated there for
$n \ge 2$ countries (p. 676), benefits with $B_j' > 0$ and $B_j'' < 0$, the maximizer of the net
benefit, with the second-order condition of footnote 19 assumed, and demands $x_j$ with
$x_j' < 0$, with (14) printed with $x_i'(\tilde s_i)$ under its sum (p. 687) and its rearrangement
on p. 688 with $x_j'(\tilde s_i)$. -/
theorem preferred_social_cost_of_carbon [DecidableEq ι] {B : ι → ℝ → ℝ} {α : ι → ℝ}
    {U : ι → Set ℝ} (hUo : ∀ i, IsOpen (U i)) (hB : ∀ i, DifferentiableOn ℝ (B i) (U i))
    (_hB' : ∀ i, StrictAntiOn (deriv (B i)) (U i)) (hα : ∀ i, 0 < α i) {i : ι} {s : ℝ}
    (hs : max s (α i) ∈ deriv (B i) '' U i)
    (hmax : IsLocalMax (fun t => B i (emissionsAtMinimum (B i) (U i) (α i) t) -
      α i * ∑ j, emissionsAtMinimum (B j) (U j) (α j) t) s)
    {x' : ι → ℝ} (hx' : ∀ j, HasDerivAt (emissionsAtMinimum (B j) (U j) (α j)) (x' j) s)
    (hx'i : x' i < 0) :
    (deriv (B i) (emissionsAtMinimum (B i) (U i) (α i) s) * x' i = α i * ∑ j, x' j ∧
      deriv (B i) (emissionsAtMinimum (B i) (U i) (α i) s) =
        α i + α i / x' i * ∑ j ∈ Finset.univ.erase i, x' j) ∧
    (∑ j ∈ Finset.univ.erase i, x' j < 0 → α i < s) ∧
    ((∀ j, B j = B i) → (∀ j, α j = α i) → (∀ j, U j = U i) →
      s = globalSocialCostOfCarbon α) ∧
    (∀ b : ι → ℝ, (∀ j, b j < 0) →
      (∀ j t, α j < t → HasDerivAt (emissionsAtMinimum (B j) (U j) (α j)) (b j) t) →
      (∀ j, α j < s) →
      s = α i + α i / b i * ∑ j ∈ Finset.univ.erase i, b j ∧
      (∀ j, j ≠ i → (∀ k, k = i ∨ k = j) →
        (b i = b j → (s < globalSocialCostOfCarbon α ↔ α i < α j) ∧
          (globalSocialCostOfCarbon α < s ↔ α j < α i)) ∧
        (α i = α j → (s < globalSocialCostOfCarbon α ↔ b j / b i < 1) ∧
          (globalSocialCostOfCarbon α < s ↔ 1 < b j / b i))) ∧
      (∀ c, (∀ j, α j / b j = c) → s = globalSocialCostOfCarbon α)) := by
  set e : ι → ℝ → ℝ := fun j => emissionsAtMinimum (B j) (U j) (α j) with he
  have hx'0 : x' i ≠ 0 := hx'i.ne
  -- country `i`'s emissions are its demand at `max s (α i)`
  have hdem : e i s ∈ U i ∧ deriv (B i) (e i s) = max s (α i) := by
    obtain ⟨y, hy, hyeq⟩ := hs
    exact ⟨Function.invFunOn_mem ⟨y, hy, hyeq⟩, Function.invFunOn_eq ⟨y, hy, hyeq⟩⟩
  -- a country whose emissions fall at `s` responds there: `s ≥ α i`
  have hsα : α i ≤ s := by
    by_contra hlt
    rw [not_le] at hlt
    have hconst : (fun _ => e i s) =ᶠ[𝓝 s] e i := by
      filter_upwards [Iio_mem_nhds hlt] with t ht
      simp only [he, emissionsAtMinimum, max_eq_right ht.le, max_eq_right hlt.le]
    have h0 := ((hx' i).congr_of_eventuallyEq hconst).unique (hasDerivAt_const s (e i s))
    exact hx'0 h0
  have hds : deriv (B i) (e i s) = s := by rw [hdem.2, max_eq_left hsα]
  -- the first-order condition
  have hBd : HasDerivAt (B i) (deriv (B i) (e i s)) (e i s) :=
    ((hB i _ hdem.1).differentiableAt ((hUo i).mem_nhds hdem.1)).hasDerivAt
  have hW : HasDerivAt (fun t => B i (e i t) - α i * ∑ j, e j t)
      (deriv (B i) (e i s) * x' i - α i * ∑ j, x' j) s :=
    (hBd.comp s (hx' i)).sub ((HasDerivAt.fun_sum fun j _ => hx' j).const_mul (α i))
  have hfoc : deriv (B i) (e i s) * x' i = α i * ∑ j, x' j := by
    have := hmax.hasDerivAt_eq_zero hW
    linarith
  have hsplit : ∀ f : ι → ℝ, ∑ j, f j = f i + ∑ j ∈ Finset.univ.erase i, f j :=
    fun f => (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  have h1b : deriv (B i) (e i s) = α i + α i / x' i * ∑ j ∈ Finset.univ.erase i, x' j := by
    rw [hsplit x'] at hfoc
    field_simp
    linarith
  refine ⟨⟨hfoc, h1b⟩, fun hS => ?_, fun hBi hαi hUi => ?_, fun b hb hlin hresp => ?_⟩
  · -- item 2
    have hneg : α i / x' i < 0 := div_neg_of_pos_of_neg (hα i) hx'i
    have := mul_pos_of_neg_of_neg hneg hS
    linarith
  · -- item 3, identical countries
    have hxj : ∀ j, x' j = x' i := fun j => by
      have h : HasDerivAt (emissionsAtMinimum (B j) (U j) (α j)) (x' i) s := by
        rw [hBi j, hαi j, hUi j]
        exact hx' i
      exact (hx' j).unique h
    have hA : globalSocialCostOfCarbon α = Fintype.card ι * α i := by
      simp only [globalSocialCostOfCarbon, hαi, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Finset.sum_congr rfl fun j _ => hxj j, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at hfoc
    have : deriv (B i) (e i s) = Fintype.card ι * α i := by
      have h := hfoc
      field_simp at h
      linarith
    rw [hA, ← this, hds]
  · -- item 4, linear demands
    have hxb : ∀ j, x' j = b j := fun j => (hx' j).unique (hlin j s (hresp j))
    have hbi0 : b i ≠ 0 := (hb i).ne
    have hs4 : s = α i + α i / b i * ∑ j ∈ Finset.univ.erase i, b j := by
      rw [← hds, h1b, hxb i, Finset.sum_congr rfl fun j _ => hxb j]
    refine ⟨hs4, fun j hji hk => ?_, fun c hc => ?_⟩
    · have herase : Finset.univ.erase i = {j} := by
        ext k
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton]
        exact ⟨fun hki => (hk k).resolve_left hki, fun hkj => hkj ▸ hji⟩
      have hA : globalSocialCostOfCarbon α = α i + α j := by
        rw [globalSocialCostOfCarbon, hsplit α, herase, Finset.sum_singleton]
      rw [herase, Finset.sum_singleton] at hs4
      refine ⟨fun hbij => ?_, fun hαij => ?_⟩
      · rw [hbij, div_mul_cancel₀ _ (hb j).ne] at hs4
        rw [hs4, hA]
        constructor <;> constructor <;> intro h <;> linarith
      · have hs' : s - globalSocialCostOfCarbon α = α i * (b j / b i - 1) := by
          rw [hs4, hA, ← hαij]
          field_simp
          ring
        have hαi := hα i
        constructor
        · constructor
          · intro h
            by_contra hc
            rw [not_lt] at hc
            nlinarith
          · intro h
            nlinarith
        · constructor
          · intro h
            by_contra hc
            rw [not_lt] at hc
            nlinarith
          · intro h
            nlinarith
    · have hc0 : c ≠ 0 := by
        rw [← hc i]
        exact div_ne_zero (hα i).ne' hbi0
      have hbj : ∀ j, b j = α j / c := fun j => by
        rw [← hc j]
        field_simp [(hb j).ne, (hα j).ne']
      rw [hs4, globalSocialCostOfCarbon, hsplit α, Finset.sum_congr rfl fun j _ => hbj j,
        ← Finset.sum_div, hbj i]
      have hai : α i ≠ 0 := (hα i).ne'
      field_simp

end Domains.Economics.Externalities.PreferredSocialCostOfCarbon

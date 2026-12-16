/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Indicator
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Supermodular set functions on the subsets of a set

A real function `f` on sets is *supermodular on the subsets of `Q`* if, for `P₁ ⊆ P₂ ⊆ Q` and
`e ∈ Q` with `e ∉ P₂`, adding `e` to `P₂` lowers `f` by at most as much as adding `e` to `P₁`:
`f P₂ - f (insert e P₂) ≤ f P₁ - f (insert e P₁)`. This is the convention of set functions of
deleted items, such as the infection bound of an edge-deletion problem. Being non-increasing on
the subsets of `Q` is Mathlib's `AntitoneOn f (Set.Iic Q)`.

## Main definitions

* `MetaMathlibExt.SetFunction.IsSupermodularOn f Q`: supermodularity on the subsets of `Q`.

## Main results

* `IsSupermodularOn.mono`, `IsSupermodularOn.add`, `IsSupermodularOn.const_mul`,
  `isSupermodularOn_sum`: restriction to a smaller set and nonnegative linear combinations.
* `isSupermodularOn_indicator_compl`, `antitone_indicator_compl`: the function equal to `c` on
  sets avoiding a fixed element `a` and to `0` on sets containing `a`.
* `IsSupermodularOn.mul`, `AntitoneOn.mul_of_nonneg`: products of nonnegative non-increasing
  supermodular functions.
* `IsSupermodularOn.of_hasSum`, `antitoneOn_of_hasSum`: sums of series of such functions.

## References

* Y. Yi, L. Shan, P. E. Paré and K. H. Johansson, *Edge Deletion Algorithms for Minimizing
  Spread in SIR Epidemic Models*, arXiv:2011.11087v1 (2020), Section 2, Definitions 2.3 and 2.4,
  and Appendix A (proof of Lemma 5.2); SIAM J. Control Optim. 60 (2022), S246–S273.
-/

@[expose] public section

namespace MetaMathlibExt.SetFunction

variable {α : Type*}

/-- **Supermodular set function on the subsets of a set.** A function `f : Set α → ℝ` is
supermodular on the subsets of `Q` when
`f P₂ - f (insert e P₂) ≤ f P₁ - f (insert e P₁)` for all sets `P₁ ⊆ P₂ ⊆ Q` and every element
`e ∈ Q` with `e ∉ P₂`.

Source: Y. Yi, L. Shan, P. E. Paré and K. H. Johansson, *Edge Deletion Algorithms for Minimizing
Spread in SIR Epidemic Models*, arXiv:2011.11087v1 (2020), Section 2, Definition 2.4, with the
power set of the ground set replaced by the subsets of `Q`. -/
def IsSupermodularOn (f : Set α → ℝ) (Q : Set α) : Prop :=
  ∀ ⦃P₁ P₂ : Set α⦄ ⦃e : α⦄, P₁ ⊆ P₂ → P₂ ⊆ Q → e ∈ Q → e ∉ P₂ →
    f P₂ - f (insert e P₂) ≤ f P₁ - f (insert e P₁)

variable {f g : Set α → ℝ} {Q Q' : Set α}

/-- **Supermodularity restricts to smaller ground sets.** If `f` is supermodular on the subsets
of `Q` and `Q' ⊆ Q`, then `f` is supermodular on the subsets of `Q'`.

Source: immediate from the definition in Y. Yi, L. Shan, P. E. Paré and K. H. Johansson,
arXiv:2011.11087v1 (2020), Section 2, Definition 2.4. -/
theorem IsSupermodularOn.mono (hf : IsSupermodularOn f Q) (h : Q' ⊆ Q) :
    IsSupermodularOn f Q' :=
  fun _ _ _ h₁ h₂ he he₂ => hf h₁ (h₂.trans h) (h he) he₂

/-- **Constant set functions are supermodular.** For every real `c` and every set `Q`, the
constant function `fun _ ↦ c` is supermodular on the subsets of `Q`.

Source: immediate from the definition in Y. Yi, L. Shan, P. E. Paré and K. H. Johansson,
arXiv:2011.11087v1 (2020), Section 2, Definition 2.4. -/
theorem isSupermodularOn_const (c : ℝ) : IsSupermodularOn (fun _ : Set α => c) Q :=
  fun _ _ _ _ _ _ _ => by simp

/-- **Sums of supermodular set functions are supermodular.** If `f` and `g` are supermodular on
the subsets of `Q`, then so is `f + g`.

Source: immediate from the definition in Y. Yi, L. Shan, P. E. Paré and K. H. Johansson,
arXiv:2011.11087v1 (2020), Section 2, Definition 2.4. -/
theorem IsSupermodularOn.add (hf : IsSupermodularOn f Q) (hg : IsSupermodularOn g Q) :
    IsSupermodularOn (f + g) Q := by
  intro P₁ P₂ e h₁ h₂ he he₂
  have := hf h₁ h₂ he he₂
  have := hg h₁ h₂ he he₂
  simp only [Pi.add_apply]
  linarith

/-- **Nonnegative multiples of supermodular set functions are supermodular.** If `f` is
supermodular on the subsets of `Q` and `0 ≤ c`, then `fun P ↦ c * f P` is supermodular on the
subsets of `Q`.

Source: immediate from the definition in Y. Yi, L. Shan, P. E. Paré and K. H. Johansson,
arXiv:2011.11087v1 (2020), Section 2, Definition 2.4. -/
theorem IsSupermodularOn.const_mul (hf : IsSupermodularOn f Q) {c : ℝ} (hc : 0 ≤ c) :
    IsSupermodularOn (fun P => c * f P) Q := by
  intro P₁ P₂ e h₁ h₂ he he₂
  have := mul_le_mul_of_nonneg_left (hf h₁ h₂ he he₂) hc
  simp only [mul_sub] at this ⊢
  exact this

/-- **Finite sums of supermodular set functions are supermodular.** If `F i` is supermodular on
the subsets of `Q` for every `i ∈ s`, then `fun P ↦ ∑ i ∈ s, F i P` is supermodular on the
subsets of `Q`.

Source: immediate from the definition in Y. Yi, L. Shan, P. E. Paré and K. H. Johansson,
arXiv:2011.11087v1 (2020), Section 2, Definition 2.4. -/
theorem isSupermodularOn_sum {ι : Type*} (s : Finset ι) {F : ι → Set α → ℝ}
    (hF : ∀ i ∈ s, IsSupermodularOn (F i) Q) :
    IsSupermodularOn (fun P => ∑ i ∈ s, F i P) Q := by
  intro P₁ P₂ e h₁ h₂ he he₂
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i hi => hF i hi h₁ h₂ he he₂

/-- **The value at sets avoiding one element is supermodular.** For an element `a`, a real `c`
and every set `Q`, the function `P ↦ (Pᶜ).indicator (fun _ ↦ c) a`, equal to `c` when `a ∉ P`
and to `0` when `a ∈ P`, is supermodular on the subsets of `Q`.

Source: Y. Yi, L. Shan, P. E. Paré and K. H. Johansson, arXiv:2011.11087v1 (2020), Appendix A,
proof of Lemma 5.2 (entries of the edge-deleted transition matrix are modular in the deleted
set). -/
theorem isSupermodularOn_indicator_compl (a : α) (c : ℝ) :
    IsSupermodularOn (fun P : Set α => (Pᶜ).indicator (fun _ => c) a) Q := by
  intro P₁ P₂ e h₁ _ _ he₂
  by_cases hae : a = e
  · subst hae
    have ha₁ : a ∉ P₁ := fun h => he₂ (h₁ h)
    simp [he₂, ha₁]
  · have key : ∀ P : Set α, (insert e P)ᶜ.indicator (fun _ => c) a = Pᶜ.indicator (fun _ => c) a :=
      fun P => by
        by_cases ha : a ∈ P
        · rw [Set.indicator_of_notMem (by simp [ha]), Set.indicator_of_notMem (by simp [ha])]
        · rw [Set.indicator_of_mem (by simp [ha, hae]), Set.indicator_of_mem (by simpa using ha)]
    simp only [key, sub_self, le_refl]

/-- **The value at sets avoiding one element is non-increasing.** For an element `a` and a real
`c` with `0 ≤ c`, the function `P ↦ (Pᶜ).indicator (fun _ ↦ c) a`, equal to `c` when `a ∉ P` and
to `0` when `a ∈ P`, is antitone in `P`.

Source: Y. Yi, L. Shan, P. E. Paré and K. H. Johansson, arXiv:2011.11087v1 (2020), Appendix A,
proof of Lemma 5.2 (entries of the edge-deleted transition matrix are non-increasing in the
deleted set). -/
theorem antitone_indicator_compl (a : α) {c : ℝ} (hc : 0 ≤ c) :
    Antitone (fun P : Set α => (Pᶜ).indicator (fun _ => c) a) := by
  intro P₁ P₂ h
  by_cases ha₂ : a ∈ P₂
  · by_cases ha₁ : a ∈ P₁ <;> simp [ha₂, ha₁, hc]
  · have ha₁ : a ∉ P₁ := fun h' => ha₂ (h h')
    simp [ha₂, ha₁]

/-- **Products of nonnegative non-increasing supermodular set functions are supermodular.** If
`f` and `g` are supermodular on the subsets of `Q`, nonnegative on every subset of `Q` and
non-increasing on the subsets of `Q`, then `f * g` is supermodular on the subsets of `Q`.

Source: Y. Yi, L. Shan, P. E. Paré and K. H. Johansson, arXiv:2011.11087v1 (2020), Appendix A,
proof of Lemma 5.2 (the product of the modular factor `M₋ₚ + D - I` with the supermodular
factor `(I - M₋ₚ)⁻¹`). -/
theorem IsSupermodularOn.mul (hf : IsSupermodularOn f Q) (hg : IsSupermodularOn g Q)
    (hf₀ : ∀ P ⊆ Q, 0 ≤ f P) (hg₀ : ∀ P ⊆ Q, 0 ≤ g P) (hfa : AntitoneOn f (Set.Iic Q))
    (hga : AntitoneOn g (Set.Iic Q)) : IsSupermodularOn (f * g) Q := by
  intro P₁ P₂ e h₁ h₂ he he₂
  have hP₁ : P₁ ⊆ Q := h₁.trans h₂
  have hi₁ : insert e P₁ ⊆ Q := Set.insert_subset he hP₁
  have hi₂ : insert e P₂ ⊆ Q := Set.insert_subset he h₂
  have a₁ : f P₂ ≤ f P₁ := hfa hP₁ h₂ h₁
  have a₂ : g (insert e P₂) ≤ g (insert e P₁) := hga hi₁ hi₂ (Set.insert_subset_insert h₁)
  have d₁ : 0 ≤ g P₂ - g (insert e P₂) := sub_nonneg.2 (hga h₂ hi₂ (Set.subset_insert e P₂))
  have d₂ : 0 ≤ f P₂ - f (insert e P₂) := sub_nonneg.2 (hfa h₂ hi₂ (Set.subset_insert e P₂))
  have t₁ : f P₂ * (g P₂ - g (insert e P₂)) ≤ f P₁ * (g P₁ - g (insert e P₁)) :=
    mul_le_mul a₁ (hg h₁ h₂ he he₂) d₁ (hf₀ P₁ hP₁)
  have t₂ : g (insert e P₂) * (f P₂ - f (insert e P₂)) ≤
      g (insert e P₁) * (f P₁ - f (insert e P₁)) :=
    mul_le_mul a₂ (hf h₁ h₂ he he₂) d₂ (hg₀ _ hi₁)
  simp only [Pi.mul_apply]
  nlinarith [t₁, t₂]

/-- **Products of nonnegative non-increasing set functions are non-increasing.** If `f` and `g`
are nonnegative on every subset of `Q` and non-increasing on the subsets of `Q`, then `f * g` is
non-increasing on the subsets of `Q`.

Source: Y. Yi, L. Shan, P. E. Paré and K. H. Johansson, arXiv:2011.11087v1 (2020), Appendix A,
proof of Lemma 5.2 (monotonicity of the product defining the infection bound). -/
theorem AntitoneOn.mul_of_nonneg (hfa : AntitoneOn f (Set.Iic Q)) (hga : AntitoneOn g (Set.Iic Q))
    (hf₀ : ∀ P ⊆ Q, 0 ≤ f P) (hg₀ : ∀ P ⊆ Q, 0 ≤ g P) : AntitoneOn (f * g) (Set.Iic Q) :=
  fun _ h₁ _ h₂ h => mul_le_mul (hfa h₁ h₂ h) (hga h₁ h₂ h) (hg₀ _ h₂) (hf₀ _ h₁)

/-- **Series of supermodular set functions have supermodular sums.** If every `F i` is
supermodular on the subsets of `Q` and, for every `P ⊆ Q`, the series `∑ i, F i P` has sum
`g P`, then `g` is supermodular on the subsets of `Q`.

Source: Y. Yi, L. Shan, P. E. Paré and K. H. Johansson, arXiv:2011.11087v1 (2020), Appendix A,
proof of Lemma 5.2 (supermodularity of `(I - M₋ₚ)⁻¹`), with the series form of the inverse
from the proof of Theorem 5.1. -/
theorem IsSupermodularOn.of_hasSum {ι : Type*} {F : ι → Set α → ℝ}
    (hF : ∀ i, IsSupermodularOn (F i) Q) (hg : ∀ P ⊆ Q, HasSum (fun i => F i P) (g P)) :
    IsSupermodularOn g Q := by
  intro P₁ P₂ e h₁ h₂ he he₂
  have hP₁ : P₁ ⊆ Q := h₁.trans h₂
  exact hasSum_le (fun i => hF i h₁ h₂ he he₂)
    ((hg P₂ h₂).sub (hg _ (Set.insert_subset he h₂)))
    ((hg P₁ hP₁).sub (hg _ (Set.insert_subset he hP₁)))

/-- **Series of non-increasing set functions have non-increasing sums.** If every `F i` is
non-increasing on the subsets of `Q` and, for every `P ⊆ Q`, the series `∑ i, F i P` has sum
`g P`, then `g` is non-increasing on the subsets of `Q`.

Source: Y. Yi, L. Shan, P. E. Paré and K. H. Johansson, arXiv:2011.11087v1 (2020), Appendix A,
proof of Lemma 5.2 (monotonicity of `(I - M₋ₚ)⁻¹`), with the series form of the inverse from
the proof of Theorem 5.1. -/
theorem antitoneOn_of_hasSum {ι : Type*} {F : ι → Set α → ℝ}
    (hF : ∀ i, AntitoneOn (F i) (Set.Iic Q)) (hg : ∀ P ⊆ Q, HasSum (fun i => F i P) (g P)) :
    AntitoneOn g (Set.Iic Q) :=
  fun _ h₁ _ h₂ h => hasSum_le (fun i => hF i h₁ h₂ h) (hg _ h₂) (hg _ h₁)

end MetaMathlibExt.SetFunction

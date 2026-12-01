/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Data.Fintype.Option
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Sums of finite products over a function space

For absolutely summable families `f i : κ → R` in a complete commutative normed ring `R`, indexed
by a finite type `ι`, the products `x ↦ ∏ i, f i (x i)` are absolutely summable over the function
space `ι → κ`, and their sum is the product of the sums. This is the infinite-sum version of
`Finset.prod_univ_sum`; Mathlib has the two-factor case `HasSum.mul`.

## Main results

* `hasSum_prod_pi_of_summable_norm`: the finite product formula for absolutely summable families.
* `hasSum_prod_pi`: the specialization to nonnegative real families.

## Implementation notes

The proof is by induction over the finite index type (`Fintype.induction_empty_option`), with
`Summable.mul_norm` and `HasSum.mul` for the step `Option ι`.
-/

@[expose] public section

namespace MetaMathlibExt

open Finset

universe u

private theorem hasSum_prod_pi_aux {R κ : Type*} [NormedCommRing R] [CompleteSpace R] :
    ∀ (ι : Type u) [Fintype ι] (f : ι → κ → R) (a : ι → R),
      (∀ i, Summable (fun k => ‖f i k‖)) → (∀ i, HasSum (f i) (a i)) →
      Summable (fun x : ι → κ => ‖∏ i, f i (x i)‖) ∧
        HasSum (fun x : ι → κ => ∏ i, f i (x i)) (∏ i, a i) := by
  refine Fintype.induction_empty_option ?_ ?_ ?_
  · intro α β _ e ih f a hnorm hf
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    obtain ⟨hn, h⟩ := ih (fun i => f (e i)) (fun i => a (e i)) (fun i => hnorm _) (fun i => hf _)
    let E := (e.arrowCongr (Equiv.refl κ)).symm
    rw [← E.summable_iff] at hn
    rw [← E.hasSum_iff] at h
    rw [← Fintype.prod_equiv e (fun i => a (e i)) a (fun _ => rfl)]
    have heq (x : β → κ) : (∏ i, f (e i) (E x i)) = ∏ b, f b (x b) :=
      Fintype.prod_equiv e _ _ fun _ => rfl
    exact ⟨hn.congr (fun x => congrArg norm (heq x)), h.congr_fun (fun x => (heq x).symm)⟩
  · intro f a _ _
    refine ⟨?_, by simp⟩
    simpa only [Fintype.prod_empty] using
      (Summable.of_finite (f := fun _ : PEmpty.{u + 1} → κ => ‖(1 : R)‖))
  · intro α _ ih f a hnorm hf
    obtain ⟨hn, hg⟩ := ih (fun i => f (some i)) (fun i => a (some i))
      (fun i => hnorm _) (fun i => hf _)
    have hp : Summable (fun z : κ × (α → κ) => ‖f none z.1 * ∏ i, f (some i) (z.2 i)‖) :=
      (hnorm none).mul_norm hn
    have hmul := (hf none).mul hg hp.of_norm
    let E := Equiv.piOptionEquivProd (β := fun _ : Option α => κ)
    rw [← E.summable_iff] at hp
    rw [← E.hasSum_iff] at hmul
    rw [Fintype.prod_option]
    refine ⟨hp.congr (fun x => ?_), hmul.congr_fun (fun x => ?_)⟩ <;>
      simp [E, Fintype.prod_option]

/-- **Finite products of absolutely summable families.** In a complete commutative normed ring,
if each family sums absolutely to `a i` for `i` in a finite type `ι`, then the products indexed by
choices `x : ι → κ` also sum absolutely, to `∏ i, a i`. -/
theorem hasSum_prod_pi_of_summable_norm {R κ : Type*} [NormedCommRing R] [CompleteSpace R]
    {ι : Type u} [Fintype ι] {f : ι → κ → R} {a : ι → R}
    (hnorm : ∀ i, Summable (fun k => ‖f i k‖)) (hf : ∀ i, HasSum (f i) (a i)) :
    Summable (fun x : ι → κ => ‖∏ i, f i (x i)‖) ∧
      HasSum (fun x : ι → κ => ∏ i, f i (x i)) (∏ i, a i) :=
  hasSum_prod_pi_aux ι f a hnorm hf

/-- A finite product of nonnegative summable families is summable over the function space, with
sum the product of the sums: `∑_{x : ι → κ} ∏ i, f i (x i) = ∏ i, ∑_k f i k`. -/
theorem hasSum_prod_pi {ι : Type u} {κ : Type*} [Fintype ι] {f : ι → κ → ℝ} {a : ι → ℝ}
    (hf0 : ∀ i k, 0 ≤ f i k) (hf : ∀ i, HasSum (f i) (a i)) :
    HasSum (fun x : ι → κ => ∏ i, f i (x i)) (∏ i, a i) :=
  (hasSum_prod_pi_of_summable_norm
    (fun i => (hf i).summable.congr fun k => (Real.norm_of_nonneg (hf0 i k)).symm) hf).2

end MetaMathlibExt

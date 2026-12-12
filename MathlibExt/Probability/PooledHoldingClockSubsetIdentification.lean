/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Anonymous dwell times with known start weights

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walks and self-loops, pp. 35–37. Vadhan describes finite walk transitions and
self-loops. This pooled holding-time observation and the subset-weight criterion are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.PooledHoldingClockSubsetIdentification
open Finset
variable {I : Type*} [Fintype I]

/-- **Anonymous dwell tail at a specified number of ticks.** At a hidden start
site $i$ of weight $w_i$, each step stays at that site with probability $h_i$ until the
first departure. Summing the survival probabilities hides the starting label.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walks and self-loops, pp. 35–37. Vadhan allows self-loops in finite walks. This
anonymous observation is defined here. -/
def tail (w h : I → ℝ) (k : ℕ) := ∑ i,w i*(h i)^k

/-- **Pooled dwell times identify weighted rate fibers, and sometimes site names.**
For a known finite start table, twice the number of sites bounds the number of successive
tail readings needed to determine the total weight at each rate. Sitewise identifiability
for every holding table in the unit cube holds exactly when no two distinct site subsets
have the same total weight. If that condition fails, binary tables already alias. For
probabilities take normalized nonnegative start weights; the algebra holds for signed weights.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walks and self-loops, pp. 35–37. Vadhan describes finite transition rows and
holding loops. The moment-prefix and labeled subset identifiability criteria are proved here. -/
theorem fibers (w : I → ℝ) :
    let obs := fun h g : I → ℝ ↦ ∀ k,k < 2*Fintype.card I → tail w h k=tail w g k
    let mass := fun (h : I → ℝ) (z : ℝ) ↦ ∑ i,if h i=z then w i else 0
    (∀ h g,obs h g ↔ ∀ z,mass h z=mass g z) ∧
      ((∀ h g : I → ℝ,(∀ i,h i∈Set.Icc (0:ℝ) 1) → (∀ i,g i∈Set.Icc (0:ℝ) 1) → obs h g → h=g) ↔
        Function.Injective (fun S : Finset I ↦ ∑ i ∈ S,w i)) := by
  classical
  intro obs mass
  have exactF (h g : I → ℝ) : obs h g ↔ ∀ z,mass h z=mass g z := by
    let V := univ.image h ∪ univ.image g
    have cover (f : I → ℝ) (inc : ∀ i,f i∈V) k : (∑ z ∈ V,mass f z*z^k)=tail w f k := by
      dsimp [mass,tail]; simp_rw [sum_mul,ite_mul,zero_mul]; rw [sum_comm]
      exact sum_congr rfl (fun i _ ↦ by simp [inc i])
    have H := cover h (fun i ↦ mem_union_left _ (mem_image_of_mem h (mem_univ i)))
    have G := cover g (fun i ↦ mem_union_right _ (mem_image_of_mem g (mem_univ i)))
    constructor
    · intro same; let e := (Fintype.equivFin V).symm; let f := fun i ↦ (e i).val
      have inj : Function.Injective f := Subtype.val_injective.comp e.injective
      let d := fun i ↦ mass h (f i)-mass g (f i)
      have bound : V.card ≤ 2*Fintype.card I := (card_union_le ..).trans (by
        have a := card_image_le (s := univ) (f := h)
        have b := card_image_le (s := univ) (f := g); simp at a b; omega)
      have zero := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (v := d) inj (fun j ↦ by
        change (∑ i,(mass h (f i)-mass g (f i))*(f i)^j.val)=0
        have eq := same j.val (lt_of_lt_of_le (by simpa using j.isLt) bound)
        rw [← H,← G] at eq
        have tr := Equiv.sum_comp e (fun v : V ↦ (mass h v.val-mass g v.val)*v.val^j.val)
        change (∑ i,((mass h (f i)-mass g (f i))*(f i)^j.val))=_ at tr
        rw [tr,sum_coe_sort V (fun t ↦ (mass h t-mass g t)*t^j.val)]
        simp_rw [sub_mul,sum_sub_distrib]; exact sub_eq_zero.mpr eq)
      intro z; by_cases hz : z∈V
      · have eq := congrFun zero (e.symm ⟨z,hz⟩); simpa [d,f,sub_eq_zero] using eq
      · have off i : h i≠z ∧ g i≠z := by constructor <;> rintro rfl <;> simp [V] at hz
        simp [mass,(off _).1,(off _).2]
    · intro same k _; rw [← H,← G]; simp_rw [same]
  refine ⟨exactF,⟨?_,?_⟩⟩
  · intro unique A B eq; let t := fun S : Finset I ↦ fun i ↦ if i∈S then (1:ℝ) else 0
    have ok S i : t S i∈Set.Icc (0:ℝ) 1 := by dsimp [t]; split_ifs <;> norm_num
    have data : obs (t A) (t B) := by
      intro k _; cases k with
      | zero => simp [tail]
      | succ k => simpa [tail,t,ite_pow,mul_ite,← sum_filter] using eq
    have hit := unique _ _ (ok A) (ok B) data; ext i; have h := congrFun hit i
    by_cases a : i∈A <;> by_cases b : i∈B <;> simp [t,a,b] at h ⊢
  · intro unique h g _ _ eq; have m := (exactF _ _).mp eq
    funext i; have e := m (h i); dsimp only [mass] at e; simp_rw [← sum_filter] at e
    have S := unique e; have inc : i∈univ.filter (fun j ↦ h j=h i) := by simp
    rw [S] at inc; exact (mem_filter.mp inc).2.symm

end MathlibExt.Probability.PooledHoldingClockSubsetIdentification

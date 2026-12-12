/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Fixed-size corruption of a two-probe parity decoder

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.6, pp. 272–273. Vadhan asks about smooth decoding under adversarial corruptions.
The xor cancellation and exact average over a fixed-size error layer here are special to this
decoder, not a generic worst-case guarantee.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.FixedBudgetXorProbeErrors
open Finset
variable {I H : Type*} [Fintype I] [DecidableEq I] [Fintype H]

/-- **Corrupt and read two bits.** Flip all bits at the selected coordinates and
return the parity of the values at the two named positions. If the positions coincide,
flipping the common coordinate twice in the read cancels exactly.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.6, pp. 272–273. Vadhan asks about smooth local decoding. This deterministic rule
analyzes just a pairwise parity answer; a clean decoder's supplied correction bit would cancel in
the same comparison. -/
def readPair (x : I → Bool) (S : Finset I) (a b : I) :=
  xor (xor (x a) (decide (a ∈ S))) (xor (x b) (decide (b ∈ S)))

/-- **Errors from an exact-size flip layer.** Take any finite law of query pairs and
a positive corruption size $k$ encoded as $r+1$. Summed over all sets of this size, the
error mass is twice a binomial coefficient times the mass of pairs with distinct endpoints.
The coefficient chooses the other $r$ corruptions after deciding which endpoint is flipped.
This also gives zero for repeated probes, even when the common point was corrupted. A fixed
corruption set has exactly its separated-pair mass as error. Uniform query marginals are
not required. For a nonempty layer divide by its cardinality to obtain the average error.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.6, pp. 272–273. The source bounds the probability that any query touches an
error. Parity may recover after two hits; this exact layer sum applies only to the xor response.
-/
theorem errors (x : I → Bool) (a b : H → I) (w : H → ℝ) (r : ℕ) :
    let err := fun S : Finset I ↦ ∑ h,
      if readPair x S (a h) (b h) ≠ xor (x (a h)) (x (b h)) then w h else 0
    (∀ S,err S=∑ h,if xor (decide (a h ∈ S)) (decide (b h ∈ S)) then w h else 0) ∧
      (∑ S ∈ (univ : Finset I).powersetCard (r+1),err S)=
        (2*((Fintype.card I-2).choose r):ℕ)*(∑ h,if a h=b h then 0 else w h) := by
  classical
  intro err
  have identity S : err S=∑ h,if xor (decide (a h ∈ S)) (decide (b h ∈ S)) then w h else 0 := by
    apply sum_congr rfl; intro h _; by_cases l : a h ∈ S <;> by_cases v : b h ∈ S <;>
      cases u : x (a h) <;> cases t : x (b h) <;> simp [readPair,l,v,u,t]
  have choose (i j : I) (ne : i ≠ j) :
      ((univ.powersetCard (r+1)).filter (fun S : Finset I ↦ i ∈ S ∧ j ∉ S)).card=
        (Fintype.card I-2).choose r := by
    let U := (univ.erase i).erase j
    have f : (univ.powersetCard (r+1)).filter (fun S : Finset I ↦ i ∈ S ∧ j ∉ S)=
        (U.powersetCard r).image (insert i) := by
      ext S; constructor
      · intro m; obtain ⟨hi,hj⟩ := (mem_filter.mp m).2
        have sz := (mem_powersetCard.mp (mem_filter.mp m).1).2
        exact mem_image.mpr ⟨S.erase i,mem_powersetCard.mpr ⟨fun t ht ↦ mem_erase.mpr
          ⟨fun e ↦ hj (e ▸ mem_of_mem_erase ht),mem_erase.mpr ⟨(mem_erase.mp ht).1,mem_univ _⟩⟩,
          by rw [card_erase_of_mem hi,sz]; omega⟩,insert_erase hi⟩
      · rintro h; obtain ⟨T,m,rfl⟩ := mem_image.mp h; obtain ⟨sub,sz⟩ := mem_powersetCard.mp m
        have out : i ∉ T := fun h ↦ (mem_erase.mp (mem_of_mem_erase (sub h))).1 rfl
        have out' : j ∉ T := fun h ↦ (mem_erase.mp (sub h)).1 rfl
        simp [mem_powersetCard,sz,ne.symm,out,out']
    rw [f,card_image_of_injOn]; swap
    · intro A ha B hb eq; have remove (C : Finset I) (m : C ∈ U.powersetCard r) :
          (insert i C).erase i=C := erase_insert (fun h ↦
            (mem_erase.mp (mem_of_mem_erase ((mem_powersetCard.mp m).1 h))).1 rfl)
      simpa only [remove _ ha,remove _ hb] using congrArg (fun T : Finset I ↦ T.erase i) eq
    dsimp [U]; rw [card_powersetCard,card_erase_of_mem (mem_erase.mpr ⟨ne.symm,mem_univ _⟩),
      card_erase_of_mem (mem_univ i),card_univ]; rfl
  refine ⟨identity,?_⟩; simp_rw [identity]; rw [sum_comm,mul_sum]; apply sum_congr rfl; intro h _
  by_cases same : a h=b h; · simp [same]
  have t (S : Finset I) : (if xor (decide (a h ∈ S)) (decide (b h ∈ S)) then w h else 0)=
      (if a h ∈ S ∧ b h ∉ S then w h else 0)+(if b h ∈ S ∧ a h ∉ S then w h else 0) := by
    by_cases l : a h ∈ S <;> by_cases q : b h ∈ S <;> simp [l,q]
  simp_rw [t,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,
    choose _ _ same,choose _ _ (Ne.symm same)]
  simp [same]; ring

end MathlibExt.InformationTheory.FixedBudgetXorProbeErrors

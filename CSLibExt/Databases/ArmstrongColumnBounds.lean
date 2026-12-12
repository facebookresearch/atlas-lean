/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.FunctionalDependencies

/-! # Lower bounds on column values in Armstrong relations

* `armstrong_two_attributes_three_values`: three distinct values in the first column.
* `armstrong_three_attributes_four_values`: four distinct values in the first column.
-/

@[expose] public section

namespace Cslib.Databases

private theorem not_entails_of_agreement {A : Type}
    (a : A) (Y X : Finset A) (b : A) (hclosed : a ∈ X → Y ⊆ X) (hb : b ∉ X) :
    ¬ Entails ({⟨{a}, Y⟩} : Finset (FD A)) ⟨X, {b}⟩ := by
  classical
  intro h
  let z : A → ℕ := fun _ => 0
  let u : A → ℕ := fun i => if i ∈ X then 0 else 1
  let r : Set (A → ℕ) := {z, u}
  have he (i : A) : u i = 0 ↔ i ∈ X := by
    by_cases hi : i ∈ X <;> simp [u, hi]
  have hs : Satisfies r ({⟨{a}, Y⟩} : Finset (FD A)) := by
    intro f hf
    rw [Finset.mem_singleton] at hf
    subst f
    intro t ht w hw htw i hi
    change t ∈ ({z, u} : Set (A → ℕ)) at ht
    change w ∈ ({z, u} : Set (A → ℕ)) at hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht hw
    rcases ht with rfl | rfl <;> rcases hw with rfl | rfl
    · rfl
    · exact ((he i).mpr (hclosed ((he a).mp
        (htw a (Finset.mem_singleton.mpr rfl)).symm) hi)).symm
    · exact (he i).mpr (hclosed ((he a).mp (htw a (Finset.mem_singleton.mpr rfl))) hi)
    · rfl
  have hz : z ∈ r := by simp [r]
  have hu : u ∈ r := by simp [r]
  have hab : ∀ i ∈ X, z i = u i := fun i hi => ((he i).mpr hi).symm
  exact hb ((he b).mp (h ℕ r hs z hz u hu hab b (Finset.mem_singleton.mpr rfl)).symm)

private theorem singleton_rhs_violation {A : Type}
    {r : Set (A → ℕ)} {X : Finset A} {b : A} (h : ¬ (FD.mk X {b}).HoldsIn r) :
    ∃ x ∈ r, ∃ y ∈ r, (∀ i ∈ X, x i = y i) ∧ x b ≠ y b := by
  classical
  by_contra hn
  apply h
  intro x hx y hy hxy i hi
  have hib : i = b := Finset.mem_singleton.mp hi
  subst i
  by_contra hne
  exact hn ⟨x, hx, y, hy, hxy, hne⟩

/-- **Three column values on two attributes.** Let `r` be a natural-valued relation on
`A, B` (`0, 1`) that satisfies exactly the functional dependencies entailed by `A → B`.
Then three rows of `r` have pairwise distinct `A` values.
Compare Abiteboul, Hull and Vianu, *Foundations of Databases*, Exercise 8.13(a), p. 188. -/
theorem armstrong_two_attributes_three_values {r : Set (Fin 2 → ℕ)}
    (hr : ∀ f : FD (Fin 2), f.HoldsIn r ↔ Entails {⟨{0}, {1}⟩} f) :
    ∃ x ∈ r, ∃ y ∈ r, ∃ z ∈ r, x 0 ≠ y 0 ∧ x 0 ≠ z 0 ∧ y 0 ≠ z 0 := by
  have hAB : (FD.mk ({0} : Finset (Fin 2)) {1}).HoldsIn r := by
    apply (hr _).mpr
    intro V R hR
    exact hR _ (Finset.mem_singleton.mpr rfl)
  have hBA := not_entails_of_agreement (A := Fin 2) 0 {1} {1} 0 (by decide) (by decide)
  have hB := not_entails_of_agreement (A := Fin 2) 0 {1} ∅ 1 (by decide) (by decide)
  obtain ⟨x, hx, y, hy, hxyB, hxyA⟩ :=
    singleton_rhs_violation (fun h => hBA ((hr _).mp h))
  obtain ⟨u, hu, v, hv, _, huv⟩ := singleton_rhs_violation (fun h => hB ((hr _).mp h))
  obtain ⟨z, hz, hzx⟩ : ∃ z ∈ r, z 1 ≠ x 1 := by
    by_cases h : u 1 = x 1
    · exact ⟨v, hv, fun e => huv (h.trans e.symm)⟩
    · exact ⟨u, hu, h⟩
  have xyB := hxyB 1 (Finset.mem_singleton.mpr rfl)
  have apart (t : Fin 2 → ℕ) (ht : t ∈ r) (htz : t 1 ≠ z 1) : t 0 ≠ z 0 := by
    intro e
    apply htz
    have agree : ∀ i ∈ ({0} : Finset (Fin 2)), t i = z i := by
      intro i hi
      have he : i = 0 := Finset.mem_singleton.mp hi
      subst i
      exact e
    exact hAB t ht z hz agree 1 (Finset.mem_singleton.mpr rfl)
  exact ⟨x, hx, y, hy, z, hz, hxyA, apart x hx (Ne.symm hzx),
    apart y hy (fun e => hzx (e.symm.trans xyB.symm))⟩

/-- **Four column values on three attributes.** Let `r` be a natural-valued relation on
`A, B, C` (`0, 1, 2`) that satisfies exactly the functional dependencies entailed by `A → BC`.
Then four rows of `r` have pairwise distinct `A` values.
Compare Abiteboul, Hull and Vianu, *Foundations of Databases*, Exercise 8.13(a), p. 188. -/
theorem armstrong_three_attributes_four_values {r : Set (Fin 3 → ℕ)}
    (hr : ∀ f : FD (Fin 3), f.HoldsIn r ↔ Entails {⟨{0}, {1, 2}⟩} f) :
    ∃ p ∈ r, ∃ q ∈ r, ∃ x ∈ r, ∃ y ∈ r,
      p 0 ≠ q 0 ∧ p 0 ≠ x 0 ∧ p 0 ≠ y 0 ∧ q 0 ≠ x 0 ∧ q 0 ≠ y 0 ∧ x 0 ≠ y 0 := by
  have hABC : (FD.mk ({0} : Finset (Fin 3)) {1, 2}).HoldsIn r := by
    apply (hr _).mpr
    intro V R hR
    exact hR _ (Finset.mem_singleton.mpr rfl)
  have hBC := not_entails_of_agreement (A := Fin 3) 0 {1, 2} {1} 2 (by decide) (by decide)
  have hCB := not_entails_of_agreement (A := Fin 3) 0 {1, 2} {2} 1 (by decide) (by decide)
  have hBCA := not_entails_of_agreement (A := Fin 3) 0 {1, 2} {1, 2} 0
    (by decide) (by decide)
  obtain ⟨x, hx, y, hy, hb, hc⟩ := singleton_rhs_violation (fun h => hBC ((hr _).mp h))
  obtain ⟨u, hu, v, hv, _, huv⟩ := singleton_rhs_violation (fun h => hCB ((hr _).mp h))
  obtain ⟨p, hp, q, hq, hpq, hpa⟩ := singleton_rhs_violation (fun h => hBCA ((hr _).mp h))
  obtain ⟨z, hz, hzx⟩ : ∃ z ∈ r, z 1 ≠ x 1 := by
    by_cases h : u 1 = x 1
    · exact ⟨v, hv, fun e => huv (h.trans e.symm)⟩
    · exact ⟨u, hu, h⟩
  let bc (t : Fin 3 → ℕ) : ℕ × ℕ := (t 1, t 2)
  have hxy : bc x ≠ bc y := fun e => hc (congrArg Prod.snd e)
  have hxz : bc x ≠ bc z := fun e => hzx (congrArg Prod.fst e.symm)
  have hyz : bc y ≠ bc z := fun e => hzx
    ((congrArg Prod.fst e).symm.trans (hb 1 (Finset.mem_singleton.mpr rfl)).symm)
  have hpqBC : bc p = bc q := Prod.ext (hpq 1 (by decide)) (hpq 2 (by decide))
  have apart (s t : Fin 3 → ℕ) (hs : s ∈ r) (ht : t ∈ r) (hst : bc s ≠ bc t) :
      s 0 ≠ t 0 := by
    intro e
    have agree : ∀ a ∈ ({0} : Finset (Fin 3)), s a = t a := by
      intro a ha
      have he : a = 0 := Finset.mem_singleton.mp ha
      subst a
      exact e
    exact hst (Prod.ext (hABC s hs t ht agree 1 (by decide))
      (hABC s hs t ht agree 2 (by decide)))
  have finish (s t : Fin 3 → ℕ) (hs : s ∈ r) (ht : t ∈ r)
      (hps : bc p ≠ bc s) (hpt : bc p ≠ bc t) (hst : bc s ≠ bc t) :
      p 0 ≠ q 0 ∧ p 0 ≠ s 0 ∧ p 0 ≠ t 0 ∧ q 0 ≠ s 0 ∧ q 0 ≠ t 0 ∧ s 0 ≠ t 0 :=
    ⟨hpa, apart p s hp hs hps, apart p t hp ht hpt,
      apart q s hq hs (fun e => hps (hpqBC.trans e)),
      apart q t hq ht (fun e => hpt (hpqBC.trans e)), apart s t hs ht hst⟩
  refine ⟨p, hp, q, hq, ?_⟩
  by_cases hpx : bc p = bc x
  · exact ⟨y, hy, z, hz, finish y z hy hz (fun e => hxy (hpx.symm.trans e))
      (fun e => hxz (hpx.symm.trans e)) hyz⟩
  · by_cases hpy : bc p = bc y
    · exact ⟨x, hx, z, hz, finish x z hx hz hpx (fun e => hyz (hpy.symm.trans e)) hxz⟩
    · exact ⟨x, hx, y, hy, finish x y hx hy hpx hpy hxy⟩

end Cslib.Databases

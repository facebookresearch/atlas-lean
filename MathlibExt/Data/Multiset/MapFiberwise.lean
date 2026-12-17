/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Setoid.Basic

/-!
# Images of multisets under maps that factor through another map

If a map `g` is constant on the fibers of a map `c`, then multisets with equal images under
`c` have equal images under `g`, and the same holds for two maps on two types that agree
where their `c`-values agree. Two maps on finite types that take each value equally often
have the same values.
-/

namespace Multiset

@[expose] public section

variable {V W : Type*} [Fintype V] [Fintype W]

/-- If `g x = g y` whenever `c x = c y`, then two multisets with the same image under `c`
have the same image under `g`. -/
theorem map_eq_of_map_eq_fiberwise {X : Type*} {α β : Type*}
    (c : X → α) (g : X → β) (H : ∀ x y : X, c x = c y → g x = g y)
    (s t : Multiset X) (h : Multiset.map c s = Multiset.map c t) :
    Multiset.map g s = Multiset.map g t := by
  let q : X → Quotient (Setoid.ker c) := Quotient.mk _
  let c' : Quotient (Setoid.ker c) → α :=
    Quotient.lift c (fun x y hxy => hxy)
  let g' : Quotient (Setoid.ker c) → β :=
    Quotient.lift g (fun x y hxy => H x y hxy)
  have hc : c = c' ∘ q := rfl
  have hg : g = g' ∘ q := rfl
  have hc'inj : Function.Injective c' := by
    intro a b hab
    induction a using Quotient.inductionOn with
    | h x =>
      induction b using Quotient.inductionOn with
      | h y =>
        apply Quotient.sound
        exact hab
  have h1 : Multiset.map c' (Multiset.map q s) =
      Multiset.map c' (Multiset.map q t) := by
    rw [Multiset.map_map, Multiset.map_map, ← hc]
    exact h
  have h2 : Multiset.map q s = Multiset.map q t :=
    Multiset.map_injective hc'inj h1
  calc Multiset.map g s = Multiset.map g' (Multiset.map q s) := by
        rw [Multiset.map_map, ← hg]
    _ = Multiset.map g' (Multiset.map q t) := by rw [h2]
    _ = Multiset.map g t := by rw [Multiset.map_map, ← hg]

/-- Let `s : Multiset X` and `t : Multiset Y` have the same image under `cG` and `cH`.
If `gG` and `gH` agree wherever `cG` and `cH` agree, and each is constant on the fibers of
its own `c`, then `s` and `t` have the same image under `gG` and `gH`. -/
theorem map_eq_of_map_eq_cross {X Y : Type*} {α β : Type*}
    {cG : X → α} {cH : Y → α} {gG : X → β} {gH : Y → β}
    {s : Multiset X} {t : Multiset Y}
    (hmulti : Multiset.map cG s = Multiset.map cH t)
    (hcross : ∀ x y, cG x = cH y → gG x = gH y)
    (hleft : ∀ x x', cG x = cG x' → gG x = gG x')
    (hright : ∀ y y', cH y = cH y' → gH y = gH y') :
    Multiset.map gG s = Multiset.map gH t := by
  have hci : (Sum.elim cG cH) ∘ Sum.inl = cG := rfl
  have hco : (Sum.elim cG cH) ∘ Sum.inr = cH := rfl
  have hgi : (Sum.elim gG gH) ∘ Sum.inl = gG := rfl
  have hgo : (Sum.elim gG gH) ∘ Sum.inr = gH := rfl
  have hST : Multiset.map (Sum.elim cG cH) (Multiset.map Sum.inl s) =
      Multiset.map (Sum.elim cG cH) (Multiset.map Sum.inr t) := by
    rw [Multiset.map_map, Multiset.map_map, hci, hco]
    exact hmulti
  have hfib : ∀ x y : X ⊕ Y, Sum.elim cG cH x = Sum.elim cG cH y →
      Sum.elim gG gH x = Sum.elim gG gH y := by
    intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y => exact hleft x y h
      | inr y => exact hcross x y h
    | inr x =>
      cases y with
      | inl y => exact (hcross y x h.symm).symm
      | inr y => exact hright x y h
  have hcon := map_eq_of_map_eq_fiberwise (Sum.elim cG cH) (Sum.elim gG gH)
    hfib _ _ hST
  rw [Multiset.map_map, Multiset.map_map, hgi, hgo] at hcon
  exact hcon

/-- If two maps `cG : V → α` and `cH : W → α` on finite types take each value equally often,
then every value of `cG` is a value of `cH`. -/
theorem exists_eq_right_of_map_univ_eq {α : Type*} {cG : V → α} {cH : W → α}
    (hmulti : Finset.univ.val.map cG = Finset.univ.val.map cH) (v : V) :
    ∃ w : W, cH w = cG v := by
  have hmem : cG v ∈ Finset.univ.val.map cH := by
    rw [← hmulti, Multiset.mem_map]
    exact ⟨v, Finset.mem_coe.mpr (Finset.mem_univ v), rfl⟩
  obtain ⟨w, -, hcw⟩ := Multiset.mem_map.mp hmem
  exact ⟨w, hcw⟩

/-- If two maps `cG : V → α` and `cH : W → α` on finite types take each value equally often,
then every value of `cH` is a value of `cG`. -/
theorem exists_eq_left_of_map_univ_eq {α : Type*} {cG : V → α} {cH : W → α}
    (hmulti : Finset.univ.val.map cG = Finset.univ.val.map cH) (w : W) :
    ∃ v : V, cG v = cH w := by
  have hmem : cH w ∈ Finset.univ.val.map cG := by
    rw [hmulti, Multiset.mem_map]
    exact ⟨w, Finset.mem_coe.mpr (Finset.mem_univ w), rfl⟩
  obtain ⟨v, -, hcv⟩ := Multiset.mem_map.mp hmem
  exact ⟨v, hcv⟩

end

end Multiset

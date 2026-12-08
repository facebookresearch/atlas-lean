/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.List.OfFn
import Mathlib.Order.WellFounded

/-!
# H-well-founded relations

For any binary relation `R`, the homogeneous lists are those in which each later entry is
`R`-related to each earlier entry. We use inductive well-foundedness of the tree of these lists
under extension by one element at the end. Ordinary well-foundedness implies H-well-foundedness
by induction on the last entry. Classically, H-well-foundedness is equivalent to the absence of
an infinite sequence with the same all-pairs property.

## References

* Stefano Berardi, Paulo Oliva, and Silvia Steila, *Proving termination of programs having
  transition invariants of height ω*, ICTCS 2014, CEUR Workshop Proceedings 1231, pp. 237–240,
  §3, p. 238 (https://ceur-ws.org/Vol-1231/short1.pdf).
-/

@[expose] public section

namespace Cslib

variable {α : Type*} {R : α → α → Prop}

/-- **H-well-foundedness.** A binary relation `R` is H-well-founded if one-step extension is
inductively well-founded on the finite `R`-homogeneous lists. A list is homogeneous when
`R` relates each later entry to each earlier entry, so the empty list and all singleton lists
are included. A child is smaller than its parent exactly when it is the parent with one entry
appended. See Berardi, Oliva, and Steila, *Proving termination of programs having transition
invariants of height ω*, §3, p. 238. -/
def HWellFounded (R : α → α → Prop) : Prop :=
  WellFounded (fun (child parent : {s : List α // s.Pairwise (fun a b => R b a)}) =>
    ∃ a, child.val = parent.val ++ [a])

/-- **Induction on homogeneous lists.** For an H-well-founded relation, a property holds on all
homogeneous lists if it holds on each such list whenever it holds on all its homogeneous
one-entry extensions. -/
theorem HWellFounded.induction (h : HWellFounded R) {P : List α → Prop}
    (step : ∀ s : List α, s.Pairwise (fun a b => R b a) →
      (∀ a, (s ++ [a]).Pairwise (fun a b => R b a) → P (s ++ [a])) → P s)
    {s : List α} (hs : s.Pairwise (fun a b => R b a)) : P s := by
  unfold HWellFounded at h
  refine WellFounded.induction (C := fun t => P t.val) h ⟨s, hs⟩ ?_
  intro t ih
  exact step t.val t.property fun a ha => ih ⟨t.val ++ [a], ha⟩ ⟨a, rfl⟩

/-- **Well-founded relations are H-well-founded.** For any binary relation `R`, ordinary
well-foundedness of `R` implies inductive well-foundedness under one-step extension of
`R`-homogeneous lists. -/
theorem hWellFounded_of_wellFounded (h : WellFounded R) : HWellFounded R := by
  unfold HWellFounded
  refine ⟨fun s => ?_⟩
  let Q (a : α) := ∀ (l : List α) (hl : (l ++ [a]).Pairwise (fun x y => R y x)),
    Acc (fun (child parent : {t : List α // t.Pairwise (fun x y => R y x)}) =>
      ∃ b, child.val = parent.val ++ [b]) ⟨l ++ [a], hl⟩
  have hsnoc (a : α) : Q a := by
    refine h.induction (C := Q) a ?_
    intro a ih l hl
    refine Acc.intro _ ?_
    rintro ⟨child, hc⟩ ⟨b, hb⟩
    change child = (l ++ [a]) ++ [b] at hb
    subst child
    have hba : R b a := (List.pairwise_append.mp hc).2.2 a (by simp) b (by simp)
    exact ih b hba (l ++ [a]) hc
  obtain ⟨l, hl⟩ := s
  rcases List.eq_nil_or_concat l with rfl | ⟨l, a, rfl⟩
  · refine Acc.intro _ ?_
    rintro ⟨child, hc⟩ ⟨a, ha⟩
    change child = [] ++ [a] at ha
    subst child
    exact hsnoc a [] hc
  · have hl' : (l ++ [a]).Pairwise (fun x y => R y x) := by
      simpa only [List.concat_eq_append] using hl
    simpa only [List.concat_eq_append] using hsnoc a l hl'

/-- **Infinite-chain characterization of H-well-foundedness.** Classically, a binary relation `R`
is H-well-founded if and only if there is no infinite sequence such that `R` relates each later
entry to each earlier entry. Equivalently, there is no infinite sequence all of whose finite
prefixes are `R`-homogeneous. -/
theorem hWellFounded_iff_no_infinite_chain :
    HWellFounded R ↔ ¬ ∃ f : ℕ → α, ∀ i j, i < j → R (f j) (f i) := by
  rw [HWellFounded, wellFounded_iff_isEmpty_descending_chain]
  constructor
  · rintro h ⟨f, hf⟩
    let initial (n : ℕ) : List α := List.ofFn fun i : Fin n => f i
    have hinitial (n : ℕ) : (initial n).Pairwise (fun x y => R y x) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simpa only [initial, List.getElem_ofFn] using hf i j hij
    have hstep (n : ℕ) : initial (n + 1) = initial n ++ [f n] := by
      simp only [initial, List.ofFn_succ', Fin.val_castSucc, Fin.val_last, List.concat_eq_append]
    exact h.false ⟨fun n => ⟨initial n, hinitial n⟩, fun n => ⟨f n, hstep n⟩⟩
  · intro h
    refine ⟨?_⟩
    rintro ⟨s, hs⟩
    choose f hf using hs
    change ∀ n, (s (n + 1)).val = (s n).val ++ [f n] at hf
    apply h ⟨f, ?_⟩
    intro i j hij
    have hmem : f i ∈ (s j).val := by
      have base : f i ∈ (s (i + 1)).val := by simp [hf i]
      have hle : i + 1 ≤ j := Nat.succ_le_of_lt hij
      clear hij
      induction j, hle using Nat.le_induction with
      | base => exact base
      | succ k _ ih => exact hf k ▸ List.mem_append_left _ ih
    have hj := (s (j + 1)).property
    rw [hf j, List.pairwise_append] at hj
    exact hj.2.2 (f i) hmem (f j) (by simp)

end Cslib

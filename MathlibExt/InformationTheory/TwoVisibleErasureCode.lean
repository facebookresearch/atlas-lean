/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace InformationTheory

/-- **Four reconstructions can fit every two visible bits on at most three coordinates.**
Suppose all but two coordinates of a binary word are erased. The encoder sees the positions
and values of the surviving bits. Its two-bit message selects one of four fixed binary
reconstructions, with no separate position information at the decoder. It can guarantee
zero errors on the visible pair exactly when the original length is at most three. This
is a worst-case finite block result, with no condition on the erased coordinates.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise V.18, p. 548, asks about compressing erasure-corrupted bits
without giving their positions to the decoder. The exact four-reconstruction cutoff here is
for a fixed number of visible coordinates, not the memoryless rate-distortion curve.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem two_visible_erasure_code (n : ℕ) :
    (∃ f : Fin n → (Bool × Bool) → Bool, ∀ i j, i ≠ j →
      Function.Surjective fun x => (f i x, f j x)) ↔ n ≤ 3 := by
  classical
  constructor
  · rintro ⟨f,h⟩
    by_cases small : n ≤ 1
    · omega
    let z := (false,false)
    have mate (i : Fin n) : ∃ x, x ≠ z ∧ f i x = f i z := by
      obtain ⟨j,hj⟩ : ∃ j : Fin n, i ≠ j := by
        by_cases hi : i.val=0
        · exact ⟨⟨1,by omega⟩,fun e => by have := congrArg Fin.val e; simp_all⟩
        · exact ⟨⟨0,by omega⟩,fun e => hi (congrArg Fin.val e)⟩
      obtain ⟨x,hx⟩ := h i j hj (f i z, !(f j z))
      refine ⟨x,?_,congrArg Prod.fst hx⟩
      intro e; subst x; have bad := congrArg Prod.snd hx
      cases v : f j z <;> simp [v] at bad
    let pick := fun i => (mate i).choose
    have mem i : pick i ∈ ({z}ᶜ : Finset (Bool × Bool)) := by simp [pick,(mate i).choose_spec.1]
    have inj : Function.Injective pick := by
      intro i j equal; by_contra ne
      have bij := (Finite.injective_iff_surjective (f := fun x => (f i x, f j x))).mpr (h i j ne)
      have a := (mate i).choose_spec.2; have b := (mate j).choose_spec.2
      change f i (pick i) = f i z at a; change f j (pick j) = f j z at b
      have bb : f j (pick i) = f j z := by rw [equal]; exact b
      exact (mate i).choose_spec.1 (bij (Prod.ext a bb))
    have bound := Finset.card_le_card_of_injOn (s := Finset.univ) (t := {z}ᶜ) pick
      (fun i _ => mem i) (fun _ _ _ _ eq => inj eq)
    simpa [Finset.card_compl,z] using bound
  · intro hn
    let g : Fin 3 → (Bool × Bool) → Bool := fun i x =>
      if i = 0 then x.1 else if i = 1 then x.2 else xor x.1 x.2
    have sur : ∀ i j : Fin 3, i ≠ j → Function.Surjective fun x => (g i x, g j x) := by decide
    let e : Fin n → Fin 3 := Fin.castLE hn
    refine ⟨fun i => g (e i),fun i j ne => sur _ _ ?_⟩
    intro eq; exact ne (Fin.ext (congrArg (fun x : Fin 3 => x.val) eq))

end InformationTheory

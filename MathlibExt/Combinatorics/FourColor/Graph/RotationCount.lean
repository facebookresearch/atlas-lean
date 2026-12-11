/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourColor.Graph.Rotation

/-!
# Counting the cycles of a rotation

The cycles of a rotation system correspond to the vertices with at least one neighbour. Conversely,
a permutation of the darts that fixes tails and has at most as many cycles as there are vertices,
in a graph without isolated vertices, is a rotation system.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

open SimpleGraph Equiv Equiv.Perm

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- A permutation fixing tails keeps tails along its cycles. -/
theorem fst_eq_of_sameCycle_of_fst {n : Perm G.Dart} (hfst : ∀ d, (n d).fst = d.fst)
    {d d' : G.Dart} (h : n.SameCycle d d') : d.fst = d'.fst := by
  have hsymm : ∀ d, (n.symm d).fst = d.fst := fun d => by
    conv_rhs => rw [← n.apply_symm_apply d]
    rw [hfst]
  obtain ⟨i, rfl⟩ := h
  induction i using Int.induction_on generalizing d with
  | zero => rfl
  | succ k ih => rw [zpow_add_one, Perm.mul_apply, ← ih (d := n d), hfst]
  | pred k ih =>
    rw [zpow_sub_one, Perm.mul_apply, ← ih (d := n⁻¹ d)]
    exact (hsymm d).symm

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- **The cycles of a rotation are the vertices.** If no vertex of $G$ is isolated, a rotation
system of $G$ has exactly as many cycles as $G$ has vertices. -/
theorem RotationSystem.numOrbits_rot (R : RotationSystem G) (h : ∀ v, ∃ w, G.Adj v w) :
    numOrbits R.rot = Fintype.card V := by
  unfold numOrbits
  rw [← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Equiv.ofBijective
    (Quotient.lift (fun d : G.Dart => d.fst) fun a b hab => R.fst_eq_of_sameCycle hab) ⟨?_, ?_⟩)
  · rintro ⟨a⟩ ⟨b⟩ hab
    exact Quotient.sound (R.sameCycle a b hab)
  · intro v
    obtain ⟨w, hw⟩ := h v
    exact ⟨⟦⟨(v, w), hw⟩⟧, rfl⟩

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- **Building a rotation system by counting.** Let $n$ be a permutation of the darts of $G$
that fixes tails, where no vertex of $G$ is isolated. If $n$ has at most as many cycles as $G$
has vertices, then any two darts with the same tail lie in one cycle of $n$. -/
theorem sameCycle_of_numOrbits_le {n : Perm G.Dart} (hfst : ∀ d, (n d).fst = d.fst)
    (h : ∀ v, ∃ w, G.Adj v w) (hle : numOrbits n ≤ Fintype.card V) {d d' : G.Dart}
    (hdd' : d.fst = d'.fst) : n.SameCycle d d' := by
  have : Finite G.Dart := Finite.of_injective _ Dart.toProd_injective
  let f : Quotient (SameCycle.setoid n) → V :=
    Quotient.lift (fun d : G.Dart => d.fst) fun a b hab => fst_eq_of_sameCycle_of_fst hfst hab
  have hsurj : Function.Surjective f := by
    intro v
    obtain ⟨w, hw⟩ := h v
    exact ⟨⟦⟨(v, w), hw⟩⟧, rfl⟩
  have hbij : Function.Bijective f := hsurj.bijective_of_nat_card_le (by
    rw [Nat.card_eq_fintype_card (α := V)]
    exact hle)
  exact Quotient.exact (hbij.1 (show f ⟦d⟧ = f ⟦d'⟧ from hdd'))

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- A permutation of the darts fixing tails, with at most as many cycles as vertices, in a graph
without isolated vertices, as a rotation system. -/
def RotationSystem.ofCount (n : Perm G.Dart) (hfst : ∀ d, (n d).fst = d.fst)
    (h : ∀ v, ∃ w, G.Adj v w) (hle : numOrbits n ≤ Fintype.card V) : RotationSystem G where
  rot := n
  fst_rot := hfst
  sameCycle _ _ hdd' := sameCycle_of_numOrbits_le hfst h hle hdd'

end MetaMathlibExt.FourColor

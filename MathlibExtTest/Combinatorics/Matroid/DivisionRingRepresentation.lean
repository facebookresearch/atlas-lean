/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Matroid.DivisionRingRepresentation
import Mathlib.Algebra.Module.Opposite
import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.Algebra.Module.ULift
import Mathlib.Combinatorics.Matroid.Constructions
import Mathlib.Combinatorics.Matroid.Map
import Mathlib.LinearAlgebra.LinearIndependent.Basic

namespace DivisionRingRepresentationTest

universe u v w

open Matroid

private def emptyRep (α : Type v) (D : Type u) [DivisionRing D] (V : Type w)
    [AddCommGroup V] [Module Dᵐᵒᵖ V] : (emptyOn α).Representation D V where
  toFun _ := 0
  indep_iff := by
    intro I hI
    have h : I = ∅ := Set.subset_empty_iff.mp hI
    subst I
    exact ⟨fun _ ↦ linearIndependent_empty_type, fun _ ↦ emptyOn_indep_iff.mpr rfl⟩

-- Neither the type of labels nor the original right module needs to be in `D`'s universe.
example (α : Type v) (D : Type u) [DivisionRing D] (V : Type w)
    [AddCommGroup V] [Module Dᵐᵒᵖ V] : (emptyOn α).IsRepresentableOver D :=
  (emptyRep α D V).isRepresentableOver

-- On the regular right module, `op a` acts by multiplication by `a` on the right.
example (D : Type u) [DivisionRing D] (a x : D) : MulOpposite.op a • x = x * a := rfl

private def loopRep (D : Type u) [DivisionRing D] :
    (loopyOn ({0} : Set ℕ)).Representation D D where
  toFun _ := 0
  indep_iff := by
    intro I _
    rw [loopyOn_indep_iff]
    exact (linearIndepOn_zero_iff (R := Dᵐᵒᵖ) (M := D) (s := I)).symm

example (D : Type u) [DivisionRing D] : ¬ (loopyOn ({0} : Set ℕ)).Indep {0} := by
  intro h
  have hLI := ((loopRep D).indep_iff (I := {0}) (by simp)).mp h
  exact hLI.ne_zero ⟨0, rfl⟩ rfl

private instance : (loopyOn ({0} : Set ℕ)).Finite := ⟨by simp⟩

-- Only the ground set needs to be finite, not the ambient type of labels.
example (D : Type u) [DivisionRing D] : (loopyOn ({0} : Set ℕ)).IsRepresentableOver D :=
  (loopRep D).isRepresentableOver

private def parallelPair : Matroid Bool :=
  (freeOn ({true} : Set Bool)).comapOn Set.univ (fun _ ↦ true)

private def parallelRep (D : Type u) [DivisionRing D] {V : Type w}
    [AddCommGroup V] [Module Dᵐᵒᵖ V] (x : V) (hx : x ≠ 0) : parallelPair.Representation D V where
  toFun _ := x
  indep_iff := by
    intro I _
    change parallelPair.Indep I ↔ LinearIndependent Dᵐᵒᵖ (fun _ : I ↦ x)
    have himage : (fun _ : Bool ↦ true) '' I ⊆ {true} := by
      rintro _ ⟨_, _, rfl⟩
      rfl
    simp only [parallelPair, comapOn_indep_iff, freeOn_indep_iff, himage, Set.subset_univ,
      and_true, true_and]
    constructor
    · intro hinj
      let : Subsingleton I := ⟨fun a b ↦ Subtype.ext (hinj a.2 b.2 rfl)⟩
      exact (linearIndependent_subsingleton_index_iff _).mpr (fun _ ↦ hx)
    · intro h a ha b hb _
      have hab : (⟨a, ha⟩ : I) = ⟨b, hb⟩ := h.injective rfl
      exact congrArg Subtype.val hab

-- A nonzero repeated vector yields independent singletons, not an independent pair.
example (D : Type u) [DivisionRing D] : parallelPair.Indep {true} :=
  ((parallelRep D (1 : D) one_ne_zero).indep_iff (I := {true}) (Set.subset_univ _)).mpr
    ((linearIndepOn_singleton_iff Dᵐᵒᵖ (v := fun _ : Bool ↦ (1 : D))).mpr one_ne_zero)

example (D : Type u) [DivisionRing D] : ¬ parallelPair.Indep Set.univ := by
  intro h
  have hLI := ((parallelRep D (1 : D) one_ne_zero).indep_iff (I := Set.univ) (Set.Subset.rfl)).mp h
  have heq : (⟨false, Set.mem_univ false⟩ : (Set.univ : Set Bool)) =
      ⟨true, Set.mem_univ true⟩ := hLI.injective rfl
  exact Bool.false_ne_true (congrArg Subtype.val heq)

-- A nonempty representation in a larger universe still witnesses representability over `D`.
example (D : Type u) [DivisionRing D] : parallelPair.IsRepresentableOver D :=
  (parallelRep D (ULift.up (1 : D) : ULift.{u + 1} D)
    (fun h ↦ one_ne_zero (congrArg ULift.down h))).isRepresentableOver

example (D : Type u) [DivisionRing D] : parallelPair.IsSkewLinear.{u, 0} :=
  ⟨D, inferInstance, (parallelRep D (1 : D) one_ne_zero).isRepresentableOver⟩

end DivisionRingRepresentationTest

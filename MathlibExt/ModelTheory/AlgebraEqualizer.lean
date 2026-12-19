/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ModelTheory.FiniteTypeAlgebra
public import Mathlib.ModelTheory.Substructures

/-!
# Equalizers of algebra homomorphisms

Mathlib's `Hom.eqLocus` is the substructure of points where two homomorphisms agree.
It has the equalizer factorization property, also for languages with relation symbols.
For finite-type algebras, the only extra condition for the equalizer carrier itself to
be an algebra of the same type is nonemptiness. A constant symbol guarantees it.
-/

@[expose] public section

namespace FirstOrder.Language.Hom

universe u v w w' w''

variable {L : Language.{u, v}} {A : Type w} {B : Type w'} {C : Type w''}
variable [L.Structure A] [L.Structure B] [L.Structure C]

/-- The two maps agree after inclusion of their equalizer. -/
theorem comp_eqLocus_subtype (f g : A →[L] B) :
    f.comp (f.eqLocus g).subtype.toHom = g.comp (f.eqLocus g).subtype.toHom :=
  Hom.ext fun x => Hom.mem_eqLocus.mp x.property

/-- A map that equalizes the two composites takes values in the equalizer. -/
def eqLocusLift (f g : A →[L] B) (h : C →[L] A) (hh : f.comp h = g.comp h) :
    C →[L] ↥(f.eqLocus g) :=
  Hom.codRestrict (f.eqLocus g) h fun x =>
    Hom.mem_eqLocus.mpr (congrArg (fun m : C →[L] B => m x) hh)

/-- Including the lifted map back into the original structure recovers the given map. -/
theorem subtype_comp_eqLocusLift (f g : A →[L] B) (h : C →[L] A) (hh : f.comp h = g.comp h) :
    (f.eqLocus g).subtype.toHom.comp (f.eqLocusLift g h hh) = h :=
  Hom.ext fun _ => rfl

/-- A map factors uniquely through the equalizer precisely when its two composites agree. -/
theorem comp_eq_iff_existsUnique_eqLocusLift (f g : A →[L] B) (h : C →[L] A) :
    f.comp h = g.comp h ↔
      ∃! k : C →[L] ↥(f.eqLocus g), (f.eqLocus g).subtype.toHom.comp k = h := by
  constructor
  · intro hh
    refine ⟨f.eqLocusLift g h hh, f.subtype_comp_eqLocusLift g h hh, ?_⟩
    intro k hk
    apply Hom.ext
    intro x
    exact Subtype.ext (congrArg (fun m : C →[L] A => m x) hk)
  · rintro ⟨k, hk, _⟩
    apply Hom.ext
    intro x
    have hx : (k x).val = h x := congrArg (fun m : C →[L] A => m x) hk
    change f (h x) = g (h x)
    rw [← hx]
    exact Hom.mem_eqLocus.mp (k x).property

/-- A nullary symbol supplies a point in every equalizer. -/
theorem eqLocus_nonempty_of_constant (f g : A →[L] B) (c : L.Functions 0) :
    Nonempty ↥(f.eqLocus g) := by
  let args : Fin 0 → A := Fin.elim0
  exact ⟨⟨Structure.funMap c args, (f.eqLocus g).fun_mem c args (fun i => Fin.elim0 i)⟩⟩

/-- A nonempty equalizer of maps out of a finite-type algebra is an algebra of the same type.
No finiteness assumption on the carrier is needed. -/
theorem eqLocus_isFiniteTypeAlgebra (f g : A →[L] B) [hA : L.IsFiniteTypeAlgebra A]
    (hne : Nonempty ↥(f.eqLocus g)) : L.IsFiniteTypeAlgebra ↥(f.eqLocus g) :=
  ⟨hA.isAlgebraic, hA.finite_functions, hne⟩

end FirstOrder.Language.Hom

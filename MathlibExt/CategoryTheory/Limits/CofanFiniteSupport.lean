/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public meta import Lean.Elab.Tactic.Omega

/-!
# Restricting a coproduct cofan to its finite support

If the objects of a natural-indexed family vanish from a given index,
the colimit cofan restricts to the finite initial segment. The proof
extends a finite cofan by zero morphisms and uses the original universal
property. This applies to locally finite families of shifted complex rows.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits.Cofan

variable {C : Type*} [Category* C] [HasZeroMorphisms C] (A : ℕ → C)

/-- Extend a finite cofan by the zero maps on the remaining objects. -/
def extendFin (k : ℕ) (s : Cofan (fun i : Fin k => A i.1)) : Cofan A :=
  Cofan.mk s.pt (fun p => if hp : p < k then s.inj ⟨p, hp⟩ else 0)

/-- A colimit cofan restricts to an initial segment containing every nonzero source object. -/
def IsColimit.restrictFin {c : Cofan A} (hc : IsColimit c) (k : ℕ)
    (hzero : ∀ p : ℕ, k ≤ p → IsZero (A p)) :
    IsColimit (Cofan.mk c.pt (fun i : Fin k => c.inj i.1)) :=
  Cofan.IsColimit.mk _
    (fun s => IsColimit.desc hc (extendFin A k s))
    (fun s i => by
      simpa only [extendFin, dif_pos i.2] using
        hc.fac (extendFin A k s) ⟨i.1⟩)
    (fun s m hm => by
      apply hc.uniq (extendFin A k s) m
      intro ⟨p⟩
      by_cases hp : p < k
      · simpa only [extendFin, dif_pos hp] using hm ⟨p, hp⟩
      · exact (hzero p (by omega)).eq_of_src _ _)

end CategoryTheory.Limits.Cofan

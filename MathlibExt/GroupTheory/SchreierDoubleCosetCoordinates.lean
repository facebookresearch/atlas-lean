/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.GroupTheory.SchreierStabilizerCoordinates
public import Mathlib.GroupTheory.DoubleCoset

/-!
# **Double coset coordinates of the original representative orbits**

Let \(T\) be an \(H\)-right transversal in \(G\), and let \(K\le G\).
Its right representative action has orbit quotient \(T/K\). The original
representative \(t\) gives the double coset \(HtK\), and this induces an
equivalence \(T/K\simeq H\backslash G/K\). Both quotient objects are the
existing orbit and double-coset quotients.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open MulOpposite

namespace Subgroup.RightTransversal

universe u
variable {G : Type u} [Group G] {H : Subgroup G}

/-- **The orbit relation is exactly double-coset membership.** For
\(s,t\in T\), \(s\in\operatorname{Orb}_K(t)\) if and only if \(s\in HtK\).

Source: derived here.
-/
theorem mem_orbit_iff_doubleCoset (K : Subgroup G) (T : H.RightTransversal)
    (t s : (T : Set G)) :
    s ∈ MulAction.orbit Kᵐᵒᵖ t ↔
      (s : G) ∈ DoubleCoset.doubleCoset (t : G) (H : Set G) (K : Set G) := by
  rw [MulAction.mem_orbit_iff, DoubleCoset.mem_doubleCoset]
  constructor
  · rintro ⟨k, hk⟩
    change T.schreierRep t (k.unop : G) = s at hk
    refine ⟨(T.schreierFactor t (k.unop : G) : G)⁻¹,
      H.inv_mem (T.schreierFactor t (k.unop : G)).property,
      (k.unop : G), k.unop.property, ?_⟩
    have h : (T.schreierFactor t (k.unop : G) : G) * (s : G) =
        (t : G) * (k.unop : G) := by
      simpa only [hk] using T.2.equiv_fst_mul_equiv_snd ((t : G) * (k.unop : G))
    simpa only [mul_assoc] using (eq_inv_mul_iff_mul_eq).mpr h
  · rintro ⟨h, hh, k, hk, hs⟩
    refine ⟨op (⟨k, hk⟩ : K), ?_⟩
    change T.schreierRep t k = s
    apply congrArg Prod.snd (T.schreierStep_eq_of_mul_eq t s k ⟨h⁻¹, H.inv_mem hh⟩ ?_)
    rw [hs]
    simp only [mul_assoc, inv_mul_cancel_left]

/-- **An orbit label maps to its original double coset.** The map
\(T/K\to H\backslash G/K\) sends \([t]\) to \(HtK\).

Source: derived here.
-/
def schreierOrbitToDoubleCoset (K : Subgroup G) (T : H.RightTransversal)
    (ω : MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G)) :
    DoubleCoset.Quotient (H : Set G) (K : Set G) :=
  Quotient.liftOn' ω (fun t => DoubleCoset.mk H K (t : G)) fun t s hts =>
    DoubleCoset.mk_eq_of_doubleCoset_eq (DoubleCoset.doubleCoset_eq_of_mem
      ((mem_orbit_iff_doubleCoset K T s t).mp hts))

/-- **The orbit-to-double-coset reader uses the given representative.**
Its value at \([t]\) is the class of \(HtK\).

Source: derived here.
-/
@[simp]
theorem schreierOrbitToDoubleCoset_mk (K : Subgroup G) (T : H.RightTransversal)
    (t : (T : Set G)) :
    schreierOrbitToDoubleCoset K T (Quotient.mk'' t) = DoubleCoset.mk H K (t : G) := rfl

/-- **Different representative orbits give different double cosets.**
The map \(T/K\to H\backslash G/K\) is injective.

Source: derived here.
-/
theorem schreierOrbitToDoubleCoset_injective (K : Subgroup G) (T : H.RightTransversal) :
    Function.Injective (schreierOrbitToDoubleCoset K T) := by
  intro ω ξ
  refine Quotient.inductionOn₂ ω ξ ?_
  intro t s he
  change DoubleCoset.mk H K (t : G) = DoubleCoset.mk H K (s : G) at he
  apply Quotient.sound
  change t ∈ MulAction.orbit Kᵐᵒᵖ s
  apply (mem_orbit_iff_doubleCoset K T s t).mpr
  rw [DoubleCoset.mem_doubleCoset]
  exact (DoubleCoset.eq).mp he.symm

/-- **Every double coset has an original transversal representative.**
The map \(T/K\to H\backslash G/K\) is surjective because every
\(g\in G\) has its original decomposition \(g=h_T(g)r_T(g)\).

Source: derived here.
-/
theorem schreierOrbitToDoubleCoset_surjective (K : Subgroup G) (T : H.RightTransversal) :
    Function.Surjective (schreierOrbitToDoubleCoset K T) := by
  intro ξ
  refine Quotient.inductionOn' ξ ?_
  intro g
  refine ⟨Quotient.mk'' (T.2.equiv g).2, ?_⟩
  change DoubleCoset.mk H K ((T.2.equiv g).2 : G) = DoubleCoset.mk H K g
  calc
    _ = DoubleCoset.mk H K ((T.2.equiv g).1 * ((T.2.equiv g).2 : G)) :=
      (DoubleCoset.mk_mem_mul (T.2.equiv g).1 ((T.2.equiv g).2 : G)).symm
    _ = _ := congrArg (DoubleCoset.mk H K) (T.2.equiv_fst_mul_equiv_snd g)

/-- **The representative-orbit and double-coset objects are equivalent.**
The proved bijection gives \(T/K\simeq H\backslash G/K\), without
any new quotient construction or comparison premise.

Source: derived here.
-/
def schreierDoubleCosetChart (K : Subgroup G) (T : H.RightTransversal) :
    MulAction.orbitRel.Quotient Kᵐᵒᵖ (T : Set G) ≃
      DoubleCoset.Quotient (H : Set G) (K : Set G) :=
  Equiv.ofBijective (schreierOrbitToDoubleCoset K T)
    ⟨schreierOrbitToDoubleCoset_injective K T, schreierOrbitToDoubleCoset_surjective K T⟩

/-- **The double-coset chart retains the original orbit label.** For
\(t\in T\), its image is \(HtK\).

Source: derived here.
-/
@[simp]
theorem schreierDoubleCosetChart_mk (K : Subgroup G) (T : H.RightTransversal)
    (t : (T : Set G)) :
    schreierDoubleCosetChart K T (Quotient.mk'' t) = DoubleCoset.mk H K (t : G) := rfl

end Subgroup.RightTransversal

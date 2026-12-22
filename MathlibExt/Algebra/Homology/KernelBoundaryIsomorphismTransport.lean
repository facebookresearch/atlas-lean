/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.KernelBoundaryEdges

/-!
# Isomorphism transport of the original native boundary rows

An actual complex isomorphism maps the boundary object and both original
short-complex rows through the existing functors. The comparison retains
the degree maps and transports short exactness, zero boundary objects and
the outgoing epimorphism criterion. No target comparison is supplied.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace HomologicalComplex.KernelBoundary

variable {C : Type u} [Category.{v} C] [Abelian C]
  {I : Type w} {c : ComplexShape I} {K L : HomologicalComplex C c}

/-- **Boundary isomorphism of an actual complex isomorphism.** Let $\mathcal C$ be an abelian
category, let $c$ be a complex shape on $I$, and write $B_i(K)=\ker(\pi_i:Z_i(K)\to H_i(K))$ for
the canonical boundary object of a complex $K$ of shape $c$. An isomorphism $e:K\cong L$ induces
the canonical isomorphism $B_i(K)\cong B_i(L)$ by the existing boundary functor.

Source: derived here. -/
def complexIso (e : K ≅ L) (i : I) : K.boundaries i ≅ L.boundaries i :=
  (functor C c i).mapIso e

@[reassoc (attr := simp)]
theorem complexIso_hom_inclusion (e : K ≅ L) (i : I) :
    (complexIso e i).hom ≫ inclusion L i = inclusion K i ≫ e.hom.f i :=
  map_inclusion e.hom i

@[reassoc (attr := simp)]
theorem complexIso_inv_inclusion (e : K ≅ L) (i : I) :
    (complexIso e i).inv ≫ inclusion K i = inclusion L i ≫ e.inv.f i :=
  map_inclusion e.inv i

/-- **Isomorphism of boundary-cycle-homology rows.** Let $\mathcal C$ be an abelian category, let
$c$ be a complex shape on $I$, and write $B_i(K)=\ker(\pi_i:Z_i(K)\to H_i(K))$ for the canonical
boundary object of a complex $K$ of shape $c$. An isomorphism $e:K\cong L$ induces an
isomorphism between their rows $B_i\to Z_i\to H_i$.

Source: derived here. -/
def cycleRowIso (e : K ≅ L) (i : I) : cycleRow K i ≅ cycleRow L i :=
  (cycleRowFunctor C c i).mapIso e

/-- **Isomorphism of cycle-term-boundary rows.** Let $\mathcal C$ be an abelian category, let $c$ be
a complex shape on $I$, and write $B_i(K)=\ker(\pi_i:Z_i(K)\to H_i(K))$ for the canonical
boundary object of a complex $K$ of shape $c$. An isomorphism $e:K\cong L$ induces an
isomorphism between their rows $Z_i\to K_i\to B_j$ for every $i,j$.

Source: derived here. -/
def outgoingRowIso (e : K ≅ L) (i j : I) : outgoingRow K i j ≅ outgoingRow L i j :=
  (outgoingRowFunctor C c i j).mapIso e

theorem outgoingRow_shortExact_iff_of_iso (e : K ≅ L) (i j : I) :
    (outgoingRow K i j).ShortExact ↔ (outgoingRow L i j).ShortExact :=
  ⟨ShortComplex.shortExact_of_iso (outgoingRowIso e i j),
    ShortComplex.shortExact_of_iso (outgoingRowIso e i j).symm⟩

theorem isZero_iff_of_complexIso (e : K ≅ L) (i : I) :
    IsZero (K.boundaries i) ↔ IsZero (L.boundaries i) :=
  ⟨fun h => h.of_iso (complexIso e i).symm, fun h => h.of_iso (complexIso e i)⟩

theorem toBoundary_epi_iff_of_complexIso (e : K ≅ L) (i j : I) :
    Epi (toBoundary K i j) ↔ Epi (toBoundary L i j) := by
  rw [toBoundary_epi_iff, toBoundary_epi_iff, isZero_iff_of_complexIso e j]

/-- **Transport of zero differentials.** Let $\mathcal C$ be an abelian category, let $c$ be a
complex shape on $I$, and write $B_i(K)=\ker(\pi_i:Z_i(K)\to H_i(K))$ for the canonical boundary
object of a complex $K$ of shape $c$. If $e:K\cong L$ and every differential of $K$ is zero,
then every differential of $L$ is zero.

Source: derived here. -/
theorem zero_differentials_of_iso (e : K ≅ L) (hK : ∀ i j, K.d i j = 0) :
    ∀ i j, L.d i j = 0 := by
  intro i j
  letI : IsIso (e.hom.f i) := by infer_instance
  apply (cancel_epi (e.hom.f i)).1
  rw [e.hom.comm, hK, CategoryTheory.Limits.zero_comp, CategoryTheory.Limits.comp_zero]

theorem zero_differentials_iff_of_iso (e : K ≅ L) :
    (∀ i j, K.d i j = 0) ↔ ∀ i j, L.d i j = 0 :=
  ⟨zero_differentials_of_iso e, zero_differentials_of_iso e.symm⟩

end HomologicalComplex.KernelBoundary

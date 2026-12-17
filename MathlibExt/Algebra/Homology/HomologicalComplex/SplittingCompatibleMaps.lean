/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.Splitting
public import Mathlib.Algebra.Homology.Additive

/-!
# Original complex maps compatible with chosen splittings

Let \(K,L\) be complexes of an arbitrary shape \(c\) in a category with zero
morphisms. For actual splittings \(s,t\), compatibility of a complex map
\(\phi:K\to L\) means \(\phi_j s_{ij}=t_{ij}\phi_i\). This condition is
imposed on the given reverse-degree maps; it does not assert that a choice of
generalized inverses is natural for every complex map.

Compatible maps are closed under identity, composition and zero. Reflexive
normalization preserves compatibility. In a preadditive category the standard
normalization also preserves it, and compatible maps are closed under addition
and subtraction. The constructions use the existing splitting record.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w uD vD

namespace HomologicalComplex.Splitting

variable {C : Type u} [Category.{v} C] {I : Type w} {c : ComplexShape I}

section ZeroMorphisms

variable [HasZeroMorphisms C] {K L M : HomologicalComplex C c}

/-- **Compatibility of the original reverse-degree maps.** In a category \(C\)
with zero morphisms, let \(K,L\) have shape \(c\) on \(I\), splittings \(s,t\),
and a complex map \(\phi:K\to L\). Compatibility means
\(\phi_j\circ s_{ij}=t_{ij}\circ\phi_i\) for every \(i,j\in I\).

Source: derived here. -/
def Compatible (s : Splitting K) (t : Splitting L) (φ : K ⟶ L) : Prop :=
  ∀ i j, s.hom i j ≫ φ.f j = φ.f i ≫ t.hom i j

/-- **The identity preserves the actual splitting.** For a complex \(K\) of
shape \(c\) in a category with zero morphisms and its splitting \(s\),
\(1_K\) is compatible with \(s,s\).

Source: derived here. -/
theorem compatible_id (s : Splitting K) : Compatible s s (𝟙 K) := by
  intro i j
  change s.hom i j ≫ 𝟙 _ = 𝟙 _ ≫ s.hom i j
  rw [Category.comp_id, Category.id_comp]

/-- **Composition preserves compatibility.** Let \(K,L,M\) have the same
shape in a category with zero morphisms. If \(\phi:K\to L\) is compatible
with \(s,t\) and \(\psi:L\to M\) with \(t,u\), then
\(\psi\circ\phi\) is compatible with \(s,u\).

Source: derived here. -/
theorem Compatible.comp {s : Splitting K} {t : Splitting L} {u : Splitting M}
    {φ : K ⟶ L} {ψ : L ⟶ M} (hφ : Compatible s t φ) (hψ : Compatible t u ψ) :
    Compatible s u (φ ≫ ψ) := by
  intro i j
  change s.hom i j ≫ (φ.f j ≫ ψ.f j) = (φ.f i ≫ ψ.f i) ≫ u.hom i j
  rw [← Category.assoc, hφ i j, Category.assoc, hψ i j, ← Category.assoc]

/-- **The zero map preserves both original splittings.** For same-shape
complexes \(K,L\) in a category with zero morphisms and splittings \(s,t\),
the map \(0:K\to L\) is compatible with them.

Source: derived here. -/
theorem compatible_zero (s : Splitting K) (t : Splitting L) : Compatible s t (0 : K ⟶ L) := by
  intro i j
  change s.hom i j ≫ 0 = 0 ≫ t.hom i j
  rw [comp_zero, zero_comp]

/-- **The outgoing differential projector is natural on a compatible map.**
Let \(\phi:K\to L\) be compatible with splittings \(s,t\) in a category
with zero morphisms. For every \(i,j\),
\(\phi_i\circ(s_{ji}\circ d^K_{ij})=(t_{ji}\circ d^L_{ij})\circ\phi_i\).

Source: derived here. -/
theorem Compatible.d_hom {s : Splitting K} {t : Splitting L} {φ : K ⟶ L}
    (h : Compatible s t φ) (i j : I) :
    (K.d i j ≫ s.hom j i) ≫ φ.f i = φ.f i ≫ (L.d i j ≫ t.hom j i) := by
  rw [Category.assoc, h j i, ← Category.assoc, ← φ.comm i j, Category.assoc]

/-- **The incoming differential projector is natural on a compatible map.**
For same-shape complexes \(K,L\), actual splittings \(s,t\), and a compatible
\(\phi\), one has
\(\phi_i\circ(d^K_{ji}\circ s_{ij})=(d^L_{ji}\circ t_{ij})\circ\phi_i\).

Source: derived here. -/
theorem Compatible.hom_d {s : Splitting K} {t : Splitting L} {φ : K ⟶ L}
    (h : Compatible s t φ) (i j : I) :
    (s.hom i j ≫ K.d j i) ≫ φ.f i = φ.f i ≫ (t.hom i j ≫ L.d j i) := by
  rw [Category.assoc, ← φ.comm j i, ← Category.assoc, h i j, Category.assoc]

/-- **Reflexive normalization preserves the original square.** Let \(K,L\)
have shape \(c\) in a category with zero morphisms, and suppose \(\phi\) is
compatible with \(s,t\). The existing reflexive components
\(r_{ij}=s_{ij}d^K_{ji}s_{ij}\) and \(r'_{ij}=t_{ij}d^L_{ji}t_{ij}\)
are compatible with the same \(\phi\).

Source: derived here. -/
theorem Compatible.reflexive {s : Splitting K} {t : Splitting L} {φ : K ⟶ L}
    (h : Compatible s t φ) : Compatible s.reflexive t.reflexive φ := by
  intro i j
  change (s.hom i j ≫ K.d j i ≫ s.hom i j) ≫ φ.f j =
    φ.f i ≫ (t.hom i j ≫ L.d j i ≫ t.hom i j)
  calc
    _ = s.hom i j ≫ K.d j i ≫ (φ.f i ≫ t.hom i j) := by
      rw [Category.assoc, Category.assoc, h i j]
    _ = s.hom i j ≫ φ.f j ≫ L.d j i ≫ t.hom i j := by
      rw [← φ.comm_assoc j i]
    _ = φ.f i ≫ (t.hom i j ≫ L.d j i ≫ t.hom i j) := by
      rw [← Category.assoc, h i j, Category.assoc]

/-- **A zero-preserving coefficient functor preserves compatibility.** Let
\(F:C\to D\) preserve zero morphisms between categories with zero morphisms.
For an arbitrary shape and a map \(\phi\) compatible with \(s,t\), the
existing mapped splittings are compatible with \(F(\phi)\).

Source: derived here. -/
theorem Compatible.map {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
    {s : Splitting K} {t : Splitting L} {φ : K ⟶ L} (h : Compatible s t φ)
    (F : C ⥤ D) [F.PreservesZeroMorphisms] :
    Compatible (s.map F) (t.map F) ((F.mapHomologicalComplex c).map φ) := by
  intro i j
  change F.map (s.hom i j) ≫ F.map (φ.f j) = F.map (φ.f i) ≫ F.map (t.hom i j)
  rw [← F.map_comp, ← F.map_comp, h i j]

private theorem iso_hom_inv_component (e : K ≅ L) (i : I) :
    e.hom.f i ≫ e.inv.f i = 𝟙 (K.X i) := by
  have h := congrArg (fun f : K ⟶ K => f.f i) e.hom_inv_id
  simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f] using h

private theorem iso_inv_hom_component (e : K ≅ L) (i : I) :
    e.inv.f i ≫ e.hom.f i = 𝟙 (L.X i) := by
  have h := congrArg (fun f : L ⟶ L => f.f i) e.inv_hom_id
  simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f] using h

/-- **The existing isomorphism transport is compatible with its forward map.**
For a splitting \(s\) of a complex \(K\) in a category with zero morphisms
and an actual complex isomorphism \(e:K\cong L\), the original \(e\) is
compatible with \(s\) and the existing transported splitting \(s^e\).

Source: derived here. -/
theorem compatible_ofIso_hom (s : Splitting K) (e : K ≅ L) :
    Compatible s (s.ofIso e) e.hom := by
  intro i j
  change s.hom i j ≫ e.hom.f j =
    e.hom.f i ≫ e.inv.f i ≫ s.hom i j ≫ e.hom.f j
  rw [← Category.assoc, iso_hom_inv_component, Category.id_comp]

/-- **The existing isomorphism transport is compatible with its inverse map.**
For \(s\) on \(K\) and an actual \(e:K\cong L\) of complexes of shape
\(c\), the map \(e^{-1}\) is compatible with \(s^e,s\). No new splitting
is chosen for the inverse route.

Source: derived here. -/
theorem compatible_ofIso_inv (s : Splitting K) (e : K ≅ L) :
    Compatible (s.ofIso e) s e.inv := by
  intro i j
  change (e.inv.f i ≫ s.hom i j ≫ e.hom.f j) ≫ e.inv.f j =
    e.inv.f i ≫ s.hom i j
  rw [Category.assoc, Category.assoc, iso_hom_inv_component, Category.comp_id]

end ZeroMorphisms

section Preadditive

variable [Preadditive C] {K L M : HomologicalComplex C c}

/-- **Addition preserves compatibility.** For complexes \(K,L\) of shape
\(c\) in preadditive \(C\), the sum of two maps compatible with the given
splittings \(s,t\) is compatible with those same splittings.

Source: derived here. -/
theorem Compatible.add {s : Splitting K} {t : Splitting L} {φ ψ : K ⟶ L}
    (hφ : Compatible s t φ) (hψ : Compatible s t ψ) : Compatible s t (φ + ψ) := by
  intro i j
  change s.hom i j ≫ (φ.f j + ψ.f j) = (φ.f i + ψ.f i) ≫ t.hom i j
  rw [Preadditive.comp_add, Preadditive.add_comp, hφ i j, hψ i j]

/-- **Subtraction preserves compatibility.** In a preadditive category,
same-shape complex maps \(\phi,\psi\) compatible with \(s,t\) have a
difference \(\phi-\psi\) compatible with the same original splittings.

Source: derived here. -/
theorem Compatible.sub {s : Splitting K} {t : Splitting L} {φ ψ : K ⟶ L}
    (hφ : Compatible s t φ) (hψ : Compatible s t ψ) : Compatible s t (φ - ψ) := by
  intro i j
  change s.hom i j ≫ (φ.f j - ψ.f j) = (φ.f i - ψ.f i) ≫ t.hom i j
  rw [Preadditive.comp_sub, Preadditive.sub_comp, hφ i j, hψ i j]

/-- **The standard normalized splitting preserves the original square.** Let
\(K,L\) have shape \(c\) in preadditive \(C\), with splittings \(s,t\)
compatible with \(\phi\). The existing normalization
\(n_{ij}=r_{ij}\circ(1-r_{\mathrm{next}(i),i}\circ d_{i,\mathrm{next}(i)})\)
is compatible with the same \(\phi\), on both complexes.

Source: derived here. -/
theorem Compatible.normalize {s : Splitting K} {t : Splitting L} {φ : K ⟶ L}
    (h : Compatible s t φ) : Compatible s.normalize t.normalize φ := by
  have hr := h.reflexive
  intro i j
  have hp :
      (𝟙 (K.X i) - K.d i (c.next i) ≫ s.reflexive.hom (c.next i) i) ≫ φ.f i =
        φ.f i ≫ (𝟙 (L.X i) - L.d i (c.next i) ≫ t.reflexive.hom (c.next i) i) := by
    rw [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id,
      hr.d_hom i (c.next i)]
  change
    ((𝟙 (K.X i) - K.d i (c.next i) ≫ s.reflexive.hom (c.next i) i) ≫
        s.reflexive.hom i j) ≫ φ.f j =
      φ.f i ≫ ((𝟙 (L.X i) - L.d i (c.next i) ≫ t.reflexive.hom (c.next i) i) ≫
        t.reflexive.hom i j)
  rw [Category.assoc, hr i j, ← Category.assoc, hp, Category.assoc]

/-- **Normalization commutes with the existing isomorphism transport.** In a
preadditive category, for a splitting \(s\) of \(K\) and an actual
isomorphism \(e:K\cong L\), normalizing \(s^e\) equals transporting
\(s\)'s normalization by the same \(e\).

Source: derived here. -/
theorem normalize_ofIso (s : Splitting K) (e : K ≅ L) :
    (s.ofIso e).normalize = s.normalize.ofIso e := by
  apply Splitting.ext
  intro i j
  have h := (compatible_ofIso_hom s e).normalize i j
  change (s.ofIso e).normalize.hom i j =
    e.inv.f i ≫ s.normalize.hom i j ≫ e.hom.f j
  calc
    _ = e.inv.f i ≫ (e.hom.f i ≫ (s.ofIso e).normalize.hom i j) := by
      rw [← Category.assoc, iso_inv_hom_component, Category.id_comp]
    _ = e.inv.f i ≫ s.normalize.hom i j ≫ e.hom.f j := by
      rw [← h, Category.assoc]

end Preadditive

end HomologicalComplex.Splitting

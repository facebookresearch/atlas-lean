/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
public import Mathlib.CategoryTheory.HomCongr

/-!
# Graded representatives under actual cochain comparison maps

Actual cochain isomorphisms transport every degree of the native Hom complex.
The calculation uses native zero-cochain composition, so the original
differentials and degree conventions are retained. It also preserves graded
composition, homotopy boundaries and the degree-zero ordinary Hom reader.

The results below are coordinate calculations for supplied cochain maps.
Right-derived specializations use the already earned original comparison
isomorphisms; no derived-functor or resolution-choice factory is constructed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v uD vD

namespace CochainComplex.HomComplex.Cochain

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {K L M K' L' M' K'' L'' : CochainComplex C ℤ}

/-- **Transport of an actual graded representative.**

**Hypotheses.** Let `C` be preadditive with independent object and morphism
universes. Let `a : K ≅ K'`, `b : L ≅ L'` be actual cochain isomorphisms,
and let `z` be a native degree `n` cochain from `K` to `L`.

The transported representative has components `a.inv.f p ≫ z.v p q ≫ b.hom.f q`.
It uses native composition with the zero cochains of these same actual maps.

Source: derived here. -/
def transport (a : K ≅ K') (b : L ≅ L') {n : ℤ} (z : Cochain K L n) :
    Cochain K' L' n :=
  ((ofHom a.inv).comp z (zero_add n)).comp (ofHom b.hom) (add_zero n)

/-- **The transported representative retains its actual component arrows.**

**Hypotheses.** In a preadditive category take actual cochain isomorphisms
`a : K ≅ K'`, `b : L ≅ L'`, a degree `n` cochain `z`, and integers `p,q`
with `p+n=q`. The component is the original component between the inverse
source comparison and the forward target comparison.

Source: derived here. -/
@[simp]
theorem transport_v (a : K ≅ K') (b : L ≅ L') {n : ℤ} (z : Cochain K L n)
    (p q : ℤ) (hpq : p + n = q) :
    (transport a b z).v p q hpq = a.inv.f p ≫ z.v p q hpq ≫ b.hom.f q := by
  simp [transport, comp_zero_cochain_v, zero_cochain_comp_v, Category.assoc]

/-- **Transport preserves the zero representative.**

**Hypotheses.** In a preadditive category take actual cochain isomorphisms
`a : K ≅ K'`, `b : L ≅ L'` and any integer degree `n`.
The original zero cochain transports to the zero cochain in the same degree.

Source: derived here. -/
@[simp]
theorem transport_zero (a : K ≅ K') (b : L ≅ L') (n : ℤ) :
    transport a b (0 : Cochain K L n) = 0 := by
  apply Cochain.ext
  intro p q hpq
  simp

/-- **Transport preserves sums of representatives.**

**Hypotheses.** In a preadditive category take actual cochain isomorphisms
`a : K ≅ K'`, `b : L ≅ L'` and two degree `n` cochains `z,w`.
Their sum transports to the sum of their actual transported components.

Source: derived here. -/
@[simp]
theorem transport_add (a : K ≅ K') (b : L ≅ L') {n : ℤ} (z w : Cochain K L n) :
    transport a b (z + w) = transport a b z + transport a b w := by
  apply Cochain.ext
  intro p q hpq
  simp [Preadditive.comp_add, Preadditive.add_comp]

/-- **Transport preserves negatives of representatives.**

**Hypotheses.** In a preadditive category take actual cochain isomorphisms
`a : K ≅ K'`, `b : L ≅ L'` and a degree `n` cochain `z`.
The negative representative transports with the same negative sign.

Source: derived here. -/
@[simp]
theorem transport_neg (a : K ≅ K') (b : L ≅ L') {n : ℤ} (z : Cochain K L n) :
    transport a b (-z) = -transport a b z := by
  apply Cochain.ext
  intro p q hpq
  simp [Preadditive.comp_neg, Preadditive.neg_comp]

/-- **Transport preserves differences of representatives.**

**Hypotheses.** In a preadditive category take actual cochain isomorphisms
`a : K ≅ K'`, `b : L ≅ L'` and degree `n` cochains `z,w`.
The difference transports to the difference of the transported representatives.

Source: derived here. -/
@[simp]
theorem transport_sub (a : K ≅ K') (b : L ≅ L') {n : ℤ} (z w : Cochain K L n) :
    transport a b (z - w) = transport a b z - transport a b w := by
  simp only [sub_eq_add_neg, transport_add, transport_neg]

/-- **The native Hom-complex differential commutes with transport.**

**Hypotheses.** In a preadditive category take actual cochain isomorphisms
`a : K ≅ K'`, `b : L ≅ L'`, a degree `n` cochain `z` and an integer `m`.
The differential from degree `n` to `m` commutes with the actual transport.
This includes the native zero differential when `m ≠ n+1`.

Source: derived here. -/
theorem transport_δ (a : K ≅ K') (b : L ≅ L') {n : ℤ} (z : Cochain K L n) (m : ℤ) :
    δ n m (transport a b z) = transport a b (δ n m z) := by
  simp only [transport, δ_comp_ofHom, δ_ofHom_comp]

/-- **Degree-zero transport is the native ordinary Hom reader.**

**Hypotheses.** In a preadditive category take actual cochain isomorphisms
`a : K ≅ K'`, `b : L ≅ L'` and an actual cochain map `f : K ⟶ L`.
Transport of the zero cochain of `f` is the zero cochain of native
`a.homCongr b f`; the original map is retained before any quotient.

Source: derived here. -/
theorem transport_ofHom (a : K ≅ K') (b : L ≅ L') (f : K ⟶ L) :
    transport a b (ofHom f) = ofHom (a.homCongr b f) := by
  apply Cochain.ext₀
  intro p
  simp [Iso.homCongr, Category.assoc]

/-- **Identity comparison maps preserve the actual representative.**

**Hypotheses.** In a preadditive category let `z` be any degree `n` cochain
between arbitrary integer-indexed complexes `K,L`.
Transport through the two identity isomorphisms gives `z` itself.

Source: derived here. -/
@[simp]
theorem transport_refl {n : ℤ} (z : Cochain K L n) :
    transport (Iso.refl K) (Iso.refl L) z = z := by
  apply Cochain.ext
  intro p q hpq
  simp

/-- **Reverse comparison maps recover the original representative.**

**Hypotheses.** In a preadditive category take actual cochain isomorphisms
`a : K ≅ K'`, `b : L ≅ L'` and a degree `n` cochain `z`.
Transport through `a,b` followed by their inverses is the original cochain.

Source: derived here. -/
@[simp]
theorem transport_symm_transport (a : K ≅ K') (b : L ≅ L') {n : ℤ}
    (z : Cochain K L n) : transport a.symm b.symm (transport a b z) = z := by
  apply Cochain.ext
  intro p q hpq
  have ha : a.hom.f p ≫ a.inv.f p = 𝟙 (K.X p) :=
    congrArg (fun f : K ⟶ K => f.f p) a.hom_inv_id
  have hb : b.hom.f q ≫ b.inv.f q = 𝟙 (L.X q) :=
    congrArg (fun f : L ⟶ L => f.f q) b.hom_inv_id
  simp only [transport_v, Iso.symm_inv, Iso.symm_hom]
  simp only [Category.assoc]
  rw [← Category.assoc (a.hom.f p) (a.inv.f p)
      (z.v p q hpq ≫ b.hom.f q ≫ b.inv.f q), ha,
    Category.id_comp, hb, Category.comp_id]

/-- **Successive coordinate comparisons compose on representatives.**

**Hypotheses.** In a preadditive category take actual cochain isomorphisms
`a : K ≅ K'`, `a' : K' ≅ K''`, `b : L ≅ L'`, `b' : L' ≅ L''`
and a degree `n` cochain `z`. The two actual transports equal transport
through the composed source and target comparisons.

Source: derived here. -/
theorem transport_trans (a : K ≅ K') (a' : K' ≅ K'')
    (b : L ≅ L') (b' : L' ≅ L'') {n : ℤ} (z : Cochain K L n) :
    transport a' b' (transport a b z) = transport (a ≪≫ a') (b ≪≫ b') z := by
  apply Cochain.ext
  intro p q hpq
  simp [Category.assoc]

/-- **Graded composition retains its original degree equation.**

**Hypotheses.** In a preadditive category take actual cochain isomorphisms
`a : K ≅ K'`, `b : L ≅ L'`, `c : M ≅ M'`, cochains `z : K → L`
of degree `n` and `w : L → M` of degree `m`, and `n+m=t`.
Transport of their native graded composite is the composite of their transports.
The middle actual comparison and inverse cancel in the original degree.

Source: derived here. -/
theorem transport_comp (a : K ≅ K') (b : L ≅ L') (c : M ≅ M')
    {n m t : ℤ} (z : Cochain K L n) (w : Cochain L M m) (hnm : n + m = t) :
    transport a c (z.comp w hnm) = (transport a b z).comp (transport b c w) hnm := by
  apply Cochain.ext
  intro p r hpr
  have hqr : (p + n) + m = r := by simpa [← hnm, add_assoc] using hpr
  have hb : b.hom.f (p + n) ≫ b.inv.f (p + n) = 𝟙 (L.X (p + n)) :=
    congrArg (fun f : L ⟶ L => f.f (p + n)) b.hom_inv_id
  rw [transport_v, comp_v z w hnm p (p + n) r rfl hqr,
    comp_v (transport a b z) (transport b c w) hnm p (p + n) r rfl hqr,
    transport_v, transport_v]
  calc
    _ = a.inv.f p ≫ z.v p (p + n) rfl ≫ (𝟙 (L.X (p + n))) ≫
        w.v (p + n) r hqr ≫ c.hom.f r := by simp only [Category.id_comp, Category.assoc]
    _ = a.inv.f p ≫ z.v p (p + n) rfl ≫
        (b.hom.f (p + n) ≫ b.inv.f (p + n)) ≫ w.v (p + n) r hqr ≫ c.hom.f r := by rw [hb]
    _ = (a.inv.f p ≫ z.v p (p + n) rfl ≫ b.hom.f (p + n)) ≫
        (b.inv.f (p + n) ≫ w.v (p + n) r hqr ≫ c.hom.f r) := by
      simp only [Category.assoc]

/-- **The actual homotopy boundary transports with its original endpoints.**

**Hypotheses.** In a preadditive category take actual cochain isomorphisms
`a : K ≅ K'`, `b : L ≅ L'`, maps `f,g : K ⟶ L` and an actual homotopy
`h : Homotopy f g`. The transported degree minus one cochain of `h` has
boundary equal to the difference of the transported zero cochains of `f,g`.

Source: derived here. -/
theorem transport_ofHomotopy_boundary (a : K ≅ K') (b : L ≅ L')
    {f g : K ⟶ L} (h : Homotopy f g) :
    δ (-1) 0 (transport a b (ofHomotopy h)) =
      ofHom (a.homCongr b f) - ofHom (a.homCongr b g) := by
  rw [transport_δ, δ_ofHomotopy, transport_sub, transport_ofHom, transport_ofHom]

/-- **An additive coefficient functor retains the actual transported representative.**

**Hypotheses.** Let `C,D` be preadditive with independent worlds and let
`F : C ⥤ D` be additive. Take actual cochain isomorphisms `a,b` in `C`
and a degree `n` representative `z`. Mapping the transported cochain equals
transport of the mapped cochain through the actual mapped comparison isomorphisms.
No preservation of K-injectivity or of quasi-isomorphisms is assumed.

Source: derived here. -/
theorem transport_map {D : Type uD} [Category.{vD} D] [Preadditive D]
    (F : C ⥤ D) [F.Additive] (a : K ≅ K') (b : L ≅ L') {n : ℤ}
    (z : Cochain K L n) :
    (transport a b z).map F =
      transport ((F.mapHomologicalComplex (.up ℤ)).mapIso a)
        ((F.mapHomologicalComplex (.up ℤ)).mapIso b) (z.map F) := by
  simp only [transport, Cochain.map_comp, Cochain.map_ofHom]
  rfl

end CochainComplex.HomComplex.Cochain

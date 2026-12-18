/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomComplexRepresentativeTransport

/-!
# Actual graded representatives on arbitrary coefficient diagrams

A family of native Hom-complex cochains is natural when the original diagram
maps commute with its graded components. Native composition with zero cochains
expresses this condition without choosing degree coordinates.

The differential and graded products preserve the condition. Actual natural
comparison isomorphisms transport these families and their original squares.
The indexing category and coefficient category have independent universes.
No additive or exact functor structure on the diagrams is required.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v uJ vJ

namespace CochainComplex.HomComplex.Cochain

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {J : Type uJ} [Category.{vJ} J]
  {F G H F' G' F'' G'' : J ⥤ CochainComplex C ℤ}

/-- **Naturality of actual graded representatives.**

**Hypotheses.** Let `J` be an arbitrary category and `C` preadditive, with
independent object and morphism universes. Let `F,G : J ⥤ CochainComplex C ℤ`
be actual diagrams and let `z j` be a degree `n` native cochain from `F(j)`
to `G(j)`. Naturality means that the original diagram maps commute with
these same cochains by native zero-cochain composition.

Source: derived here. -/
def IsNatural {n : ℤ} (z : ∀ j : J, Cochain (F.obj j) (G.obj j) n) : Prop :=
  ∀ (j k : J) (f : j ⟶ k),
    (ofHom (F.map f)).comp (z k) (zero_add n) =
      (z j).comp (ofHom (G.map f)) (add_zero n)

/-- **The naturality condition is exactly the original graded component square.**

**Hypotheses.** Use arbitrary independent-world diagrams `F,G` and a degree
`n` cochain family `z`. Its native naturality condition is equivalent to
`F(f).f p ≫ (z k).v p q = (z j).v p q ≫ G(f).f q` for every original
index arrow `f : j ⟶ k` and integer pair with `p+n=q`.

Source: derived here. -/
theorem isNatural_iff {n : ℤ} (z : ∀ j : J, Cochain (F.obj j) (G.obj j) n) :
    IsNatural z ↔ ∀ (j k : J) (f : j ⟶ k) (p q : ℤ) (hpq : p + n = q),
      (F.map f).f p ≫ (z k).v p q hpq = (z j).v p q hpq ≫ (G.map f).f q := by
  constructor
  · intro hz j k f p q hpq
    simpa only [zero_cochain_comp_v, comp_zero_cochain_v, ofHom_v] using
      congr_v (hz j k f) p q hpq
  · intro hz j k f
    apply Cochain.ext
    intro p q hpq
    simpa only [zero_cochain_comp_v, comp_zero_cochain_v, ofHom_v] using hz j k f p q hpq

/-- **The native Hom-complex differential retains every original diagram square.**

**Hypotheses.** Use arbitrary independent-world diagrams `F,G` and a
natural degree `n` cochain family `z`. For any integer `m`, the family
`δ n m (z j)` is natural for the same original diagrams and index arrows.
The conclusion includes the native off-shape zero differentials.

Source: derived here. -/
theorem IsNatural.δ {n : ℤ} {z : ∀ j : J, Cochain (F.obj j) (G.obj j) n}
    (hz : IsNatural z) (m : ℤ) : IsNatural (fun j => δ n m (z j)) := by
  intro j k f
  simpa only [δ_ofHom_comp, δ_comp_ofHom] using congrArg (δ n m) (hz j k f)

/-- **The actual zero family is natural on every diagram.**

**Hypotheses.** Let `J` be any category, `C` preadditive, and `F,G` actual
cochain-complex diagrams with independent worlds. The zero cochain in every
degree `n` gives a natural family for the original diagram maps.

Source: derived here. -/
theorem isNatural_zero (n : ℤ) :
    IsNatural (F := F) (G := G) (fun j => (0 : Cochain (F.obj j) (G.obj j) n)) := by
  intro j k f
  simp

/-- **Sums of actual natural representatives remain natural.**

**Hypotheses.** Use actual independent-world diagrams `F,G` and natural
degree `n` cochain families `z,w`. Their pointwise sum retains the same
original diagram squares, using native bilinearity of cochain composition.

Source: derived here. -/
theorem IsNatural.add {n : ℤ}
    {z w : ∀ j : J, Cochain (F.obj j) (G.obj j) n}
    (hz : IsNatural z) (hw : IsNatural w) : IsNatural (fun j => z j + w j) := by
  intro j k f
  rw [Cochain.comp_add, Cochain.add_comp, hz j k f, hw j k f]

/-- **Negatives of actual natural representatives retain the original squares.**

**Hypotheses.** Use actual independent-world diagrams `F,G` and a natural
degree `n` cochain family `z`. Its pointwise negative is natural for the
same diagram maps and integer degree.

Source: derived here. -/
theorem IsNatural.neg {n : ℤ} {z : ∀ j : J, Cochain (F.obj j) (G.obj j) n}
    (hz : IsNatural z) : IsNatural (fun j => -z j) := by
  intro j k f
  rw [Cochain.comp_neg, Cochain.neg_comp, hz j k f]

/-- **Graded products of actual natural representatives retain the middle diagram.**

**Hypotheses.** Use actual diagrams `F,G,H`, a natural family `z : F → G`
of degree `n`, a natural family `w : G → H` of degree `m`, and `n+m=t`.
Their pointwise native composite is natural for the original source and
target diagrams. The native associativity laws retain the common middle
diagram maps and the original degree equation.

Source: derived here. -/
theorem IsNatural.comp {n m t : ℤ}
    {z : ∀ j : J, Cochain (F.obj j) (G.obj j) n}
    {w : ∀ j : J, Cochain (G.obj j) (H.obj j) m}
    (hz : IsNatural z) (hw : IsNatural w) (hnm : n + m = t) :
    IsNatural (fun j => (z j).comp (w j) hnm) := by
  intro j k f
  calc
    _ = ((ofHom (F.map f)).comp (z k) (zero_add n)).comp (w k) hnm :=
      (comp_assoc_of_first_is_zero_cochain (ofHom (F.map f)) (z k) (w k) hnm).symm
    _ = ((z j).comp (ofHom (G.map f)) (add_zero n)).comp (w k) hnm :=
      congrArg (fun v => v.comp (w k) hnm) (hz j k f)
    _ = (z j).comp ((ofHom (G.map f)).comp (w k) (zero_add m)) hnm :=
      comp_assoc_of_second_is_zero_cochain (z j) (ofHom (G.map f)) (w k) hnm
    _ = (z j).comp ((w j).comp (ofHom (H.map f)) (add_zero m)) hnm :=
      congrArg (fun v => (z j).comp v hnm) (hw j k f)
    _ = ((z j).comp (w j) hnm).comp (ofHom (H.map f)) (add_zero t) :=
      (comp_assoc_of_third_is_zero_cochain (z j) (w j) (ofHom (H.map f)) hnm).symm

/-- **Actual natural comparison isomorphisms transport the graded family.**

**Hypotheses.** Let `J` and preadditive `C` have independent worlds. Take
actual natural cochain-complex isomorphisms `a : F ≅ F'`, `b : G ≅ G'`
and a degree `n` cochain family `z`. The result uses their actual component
isomorphisms and the previously defined graded representative reader.

Source: derived here. -/
def diagramTransport (a : F ≅ F') (b : G ≅ G') {n : ℤ}
    (z : ∀ j : J, Cochain (F.obj j) (G.obj j) n) :
    ∀ j : J, Cochain (F'.obj j) (G'.obj j) n :=
  fun j => transport (a.app j) (b.app j) (z j)

/-- **The actual comparison maps retain all original coefficient squares.**

**Hypotheses.** Use arbitrary independent-world diagrams and actual natural
comparison isomorphisms `a : F ≅ F'`, `b : G ≅ G'`. If a degree `n`
cochain family `z` is natural, its actual transported family is natural.
The proof uses the original inverse source-comparison square and forward
target-comparison square at each actual index arrow.

Source: derived here. -/
theorem IsNatural.diagramTransport (a : F ≅ F') (b : G ≅ G') {n : ℤ}
    {z : ∀ j : J, Cochain (F.obj j) (G.obj j) n} (hz : IsNatural z) :
    IsNatural (diagramTransport a b z) := by
  apply (isNatural_iff _).mpr
  intro j k f p q hpq
  have ha : (F'.map f).f p ≫ (a.app k).inv.f p =
      (a.app j).inv.f p ≫ (F.map f).f p :=
    congrArg (fun v : F'.obj j ⟶ F.obj k => v.f p) (a.inv.naturality f)
  have hb : (G.map f).f q ≫ (b.app k).hom.f q =
      (b.app j).hom.f q ≫ (G'.map f).f q :=
    congrArg (fun v : G.obj j ⟶ G'.obj k => v.f q) (b.hom.naturality f)
  have hc := (isNatural_iff z).mp hz j k f p q hpq
  simp only [diagramTransport, transport_v]
  calc
    _ = (a.app j).inv.f p ≫ (F.map f).f p ≫ (z k).v p q hpq ≫ (b.app k).hom.f q := by
      simpa only [Category.assoc] using
        congrArg (fun v => v ≫ (z k).v p q hpq ≫ (b.app k).hom.f q) ha
    _ = (a.app j).inv.f p ≫ (z j).v p q hpq ≫ (G.map f).f q ≫ (b.app k).hom.f q := by
      simpa only [Category.assoc] using
        congrArg (fun v => (a.app j).inv.f p ≫ v ≫ (b.app k).hom.f q) hc
    _ = ((a.app j).inv.f p ≫ (z j).v p q hpq ≫ (b.app j).hom.f q) ≫ (G'.map f).f q := by
      simpa only [Category.assoc] using
        congrArg (fun v => (a.app j).inv.f p ≫ (z j).v p q hpq ≫ v) hb

/-- **The differential and actual diagram transport commute pointwise.**

**Hypotheses.** Use arbitrary independent-world diagrams and actual natural
comparison isomorphisms `a,b`. For any degree `n` family `z` and integer
`m`, transport of its native differential is the differential of its actual
transport. The index objects and original cochain differentials are unchanged.

Source: derived here. -/
theorem diagramTransport_δ (a : F ≅ F') (b : G ≅ G') {n : ℤ}
    (z : ∀ j : J, Cochain (F.obj j) (G.obj j) n) (m : ℤ) :
    diagramTransport a b (fun j => δ n m (z j)) =
      fun j => δ n m (diagramTransport a b z j) := by
  funext j
  exact (transport_δ (a.app j) (b.app j) (z j) m).symm

/-- **Actual inverse diagram comparisons recover every graded family.**

**Hypotheses.** Use arbitrary independent-world diagrams, actual natural
comparison isomorphisms `a,b` and a degree `n` cochain family `z`.
The two reverse component comparisons recover the original family exactly.
No naturality condition or comparison outcome is supplied as an assumption.

Source: derived here. -/
@[simp]
theorem diagramTransport_symm_transport (a : F ≅ F') (b : G ≅ G') {n : ℤ}
    (z : ∀ j : J, Cochain (F.obj j) (G.obj j) n) :
    diagramTransport a.symm b.symm (diagramTransport a b z) = z := by
  funext j
  change transport (a.app j).symm (b.app j).symm
    (transport (a.app j) (b.app j) (z j)) = z j
  exact transport_symm_transport (a.app j) (b.app j) (z j)

/-- **Successive actual diagram comparison paths compose on representatives.**

**Hypotheses.** Use arbitrary independent-world diagrams, actual natural
comparison isomorphisms `a : F ≅ F'`, `a' : F' ≅ F''`, `b : G ≅ G'`,
`b' : G' ≅ G''` and a degree `n` cochain family `z`. Successive transport
equals transport through their actual composite natural isomorphisms.

Source: derived here. -/
theorem diagramTransport_trans (a : F ≅ F') (a' : F' ≅ F'')
    (b : G ≅ G') (b' : G' ≅ G'') {n : ℤ}
    (z : ∀ j : J, Cochain (F.obj j) (G.obj j) n) :
    diagramTransport a' b' (diagramTransport a b z) = diagramTransport (a ≪≫ a') (b ≪≫ b') z := by
  funext j
  simp only [diagramTransport, NatIso.trans_app, transport_trans]

end CochainComplex.HomComplex.Cochain

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiberDownNatQuasiIso

/-!
# Tests for down-`ℕ` homotopy-cofiber quasi-isomorphisms

These tests consume the three public quasi-isomorphism and acyclicity results,
pin the zero-extension boundary at degrees `0` and `-1`, and exercise the
single-term cone augmentation needed by finite-resolution comparisons.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

universe v u

namespace MathlibExtTest.Algebra.Homology.HomotopyCofiberDownNatQuasiIsoTests

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The acyclicity endpoint applies to an arbitrary homotopy equivalence. -/
example {K L : ChainComplex C ℕ} (e : HomotopyEquiv K L) :
    (HomologicalComplex.homotopyCofiber e.hom).Acyclic :=
  e.homotopyCofiber_acyclic

/-- In particular, the homotopy cofiber of an identity is acyclic. -/
example (K : ChainComplex C ℕ) :
    (HomologicalComplex.homotopyCofiber (𝟙 K)).Acyclic := by
  simpa using (HomotopyEquiv.refl K).homotopyCofiber_acyclic

/-- A quasi-isomorphism on both sides of an arbitrary arrow square induces
a quasi-isomorphism on the canonical homotopy-cofiber map. -/
example {K L K' L' : ChainComplex C ℕ}
    {f : K ⟶ L} {g : K' ⟶ L'}
    (a : Arrow.mk f ⟶ Arrow.mk g)
    (ha : QuasiIso a.left) (hb : QuasiIso a.right) :
    QuasiIso
      (HomologicalComplex.homotopyCofiber.mapArrowHom
        f g (fun j : ℕ ↦ ⟨j + 1, by simp⟩) a) :=
  HomologicalComplex.homotopyCofiber.quasiIso_mapArrowHom_downNat
    a ha hb

/-- The canonical homotopy-cofiber descent of an arbitrary short-exact
sequence is a quasi-isomorphism. -/
example (S : ShortComplex (ChainComplex C ℕ)) (hS : S.ShortExact) :
    QuasiIso
      (HomologicalComplex.homotopyCofiber.descShortComplex S) :=
  HomologicalComplex.homotopyCofiber.quasiIso_descShortComplex_downNat
    S hS

/-- The identity-to-zero short complex gives the canonical quasi-isomorphism
from the identity cone to the zero complex. -/
example (L : ChainComplex C ℕ) :
    let S : ShortComplex (ChainComplex C ℕ) :=
      ShortComplex.mk (𝟙 L)
        (0 : L ⟶ (HomologicalComplex.zero : ChainComplex C ℕ)) (by simp)
    S.ShortExact ∧
      QuasiIso
        (HomologicalComplex.homotopyCofiber.descShortComplex S) := by
  dsimp only
  let S : ShortComplex (ChainComplex C ℕ) :=
    ShortComplex.mk (𝟙 L)
      (0 : L ⟶ (HomologicalComplex.zero : ChainComplex C ℕ)) (by simp)
  change S.ShortExact ∧
    QuasiIso (HomologicalComplex.homotopyCofiber.descShortComplex S)
  have hS : S.ShortExact := by
    refine ShortComplex.ShortExact.mk'
      ((S.exact_iff_epi (by rfl)).2 ?_) ?_ ?_
    · dsimp only [S]
      infer_instance
    · dsimp only [S]
      infer_instance
    · exact HomologicalComplex.isZero_zero.epi S.g
  exact ⟨hS,
    HomologicalComplex.homotopyCofiber.quasiIso_descShortComplex_downNat
      S hS⟩

/-- At integer degree zero, the cone of the extended map has exactly the
formal source-degree `-1` summand, and that summand is zero. -/
example {K L : ChainComplex C ℕ} (f : K ⟶ L) :
    (HomologicalComplex.homotopyCofiber
        (HomologicalComplex.extendMap f
          ComplexShape.embeddingDownNatToInt)).X (0 : ℤ) ≅
      (L.extend ComplexShape.embeddingDownNatToInt).X (0 : ℤ) := by
  have hKneg : IsZero
      ((K.extend ComplexShape.embeddingDownNatToInt).X (-1 : ℤ)) :=
    K.isZero_extend_X ComplexShape.embeddingDownNatToInt (-1)
      ((ComplexShape.notMem_range_embeddingDownNatToInt_iff (-1)).2
        (by omega))
  refine
    (HomologicalComplex.homotopyCofiber.XIsoBiprod
      (HomologicalComplex.extendMap f
        ComplexShape.embeddingDownNatToInt)
      (0 : ℤ) (-1 : ℤ) (by simp)).trans ?_
  exact
    { hom := biprod.snd
      inv := biprod.inr
      hom_inv_id := by
        rw [← biprod.total, hKneg.eq_of_tgt biprod.fst 0,
          zero_comp, zero_add]
      inv_hom_id := by simp }

/-- At integer degree `-1`, both the integer cone and the extension of the
down-`ℕ` cone have zero carrier. -/
example {K L : ChainComplex C ℕ} (f : K ⟶ L) :
    IsZero
        ((HomologicalComplex.homotopyCofiber
          (HomologicalComplex.extendMap f
            ComplexShape.embeddingDownNatToInt)).X (-1 : ℤ)) ∧
      IsZero
        (((HomologicalComplex.homotopyCofiber f).extend
          ComplexShape.embeddingDownNatToInt).X (-1 : ℤ)) := by
  constructor
  · have hL : IsZero
        ((L.extend ComplexShape.embeddingDownNatToInt).X (-1 : ℤ)) :=
      L.isZero_extend_X ComplexShape.embeddingDownNatToInt (-1)
        ((ComplexShape.notMem_range_embeddingDownNatToInt_iff (-1)).2
          (by omega))
    have hK : ∀ j : ℤ,
        (ComplexShape.down ℤ).Rel (-1 : ℤ) j →
          IsZero ((K.extend ComplexShape.embeddingDownNatToInt).X j) := by
      intro j hj
      apply K.isZero_extend_X ComplexShape.embeddingDownNatToInt j
      apply (ComplexShape.notMem_range_embeddingDownNatToInt_iff j).2
      simp only [ComplexShape.down_Rel] at hj
      omega
    exact HomologicalComplex.homotopyCofiber.isZero_X
      (HomologicalComplex.extendMap f
        ComplexShape.embeddingDownNatToInt) (-1 : ℤ) hL hK
  · exact
      (HomologicalComplex.homotopyCofiber f).isZero_extend_X
        ComplexShape.embeddingDownNatToInt (-1)
        ((ComplexShape.notMem_range_embeddingDownNatToInt_iff (-1)).2
          (by omega))

/-- The finite-resolution consumer: two quasi-isomorphic augmentations over
the first arrow of a short-exact sequence induce a quasi-isomorphic cone
augmentation, whose restriction to the second resolution is the expected
augmentation followed by the quotient arrow. -/
example (S : ShortComplex C) (hS : S.ShortExact)
    {R₁ R₂ : ChainComplex C ℕ} (c : R₁ ⟶ R₂)
    (ε₁ : R₁ ⟶ (ChainComplex.single₀ C).obj S.X₁)
    (ε₂ : R₂ ⟶ (ChainComplex.single₀ C).obj S.X₂)
    (hcomm : ε₁ ≫ (ChainComplex.single₀ C).map S.f = c ≫ ε₂)
    (hε₁ : QuasiIso ε₁) (hε₂ : QuasiIso ε₂) :
    ∃ (q : HomologicalComplex.homotopyCofiber c ⟶
        (ChainComplex.single₀ C).obj S.X₃),
      QuasiIso q ∧
        HomologicalComplex.homotopyCofiber.inr c ≫ q =
          ε₂ ≫ (ChainComplex.single₀ C).map S.g := by
  let T : ShortComplex (ChainComplex C ℕ) :=
    S.map (ChainComplex.single₀ C)
  have hT : T.ShortExact := by
    dsimp only [T]
    exact hS.map_of_exact (ChainComplex.single₀ C)
  let a : Arrow.mk c ⟶ Arrow.mk T.f :=
    Arrow.homMk' ε₁ ε₂ (by
      change ε₁ ≫ (ChainComplex.single₀ C).map S.f = c ≫ ε₂
      exact hcomm)
  have haLeft : QuasiIso a.left := by
    change QuasiIso ε₁
    exact hε₁
  have haRight : QuasiIso a.right := by
    change QuasiIso ε₂
    exact hε₂
  have hcone : QuasiIso
      (HomologicalComplex.homotopyCofiber.mapArrowHom
        c T.f (fun j : ℕ ↦ ⟨j + 1, by simp⟩) a) :=
    HomologicalComplex.homotopyCofiber.quasiIso_mapArrowHom_downNat
      a haLeft haRight
  have hdesc : QuasiIso
      (HomologicalComplex.homotopyCofiber.descShortComplex T) :=
    HomologicalComplex.homotopyCofiber.quasiIso_descShortComplex_downNat
      T hT
  let q : HomologicalComplex.homotopyCofiber c ⟶
      (ChainComplex.single₀ C).obj S.X₃ :=
    HomologicalComplex.homotopyCofiber.mapArrowHom
        c T.f (fun j : ℕ ↦ ⟨j + 1, by simp⟩) a ≫
      HomologicalComplex.homotopyCofiber.descShortComplex T
  have hq : QuasiIso q := by
    dsimp only [q]
    exact quasiIso_comp _ _ (hφ := hcone) (hφ' := hdesc)
  refine ⟨q, hq, ?_⟩
  dsimp only [q]
  rw [← Category.assoc,
    HomologicalComplex.homotopyCofiber.inr_mapArrowHom,
    Category.assoc,
    HomologicalComplex.homotopyCofiber.inr_descShortComplex]
  rfl

/-- The extension/cone comparison has the forward orientation used by the
production transport; the same term cannot inhabit the reverse orientation. -/
example {K L : ChainComplex C ℕ} (f : K ⟶ L)
    (_comparison :
      HomologicalComplex.homotopyCofiber
          (HomologicalComplex.extendMap f
            ComplexShape.embeddingDownNatToInt) ≅
        (HomologicalComplex.homotopyCofiber f).extend
          ComplexShape.embeddingDownNatToInt) : True := by
  fail_if_success
    let _reversed :
        (HomologicalComplex.homotopyCofiber f).extend
            ComplexShape.embeddingDownNatToInt ≅
          HomologicalComplex.homotopyCofiber
            (HomologicalComplex.extendMap f
              ComplexShape.embeddingDownNatToInt) :=
      _comparison
  trivial

/-- Mathlib's `embeddingDownNat` lands in `up ℤ`, not `down ℤ`. -/
example (_K : ChainComplex C ℕ) : True := by
  fail_if_success
    let _wrongShape : ChainComplex C ℤ :=
      _K.extend ComplexShape.embeddingDownNat
  trivial

/-- Swapping the two vertical sides does not define the extended arrow
square. -/
example {K L K' L' : ChainComplex C ℕ}
    {f : K ⟶ L} {g : K' ⟶ L'}
    (_a : Arrow.mk f ⟶ Arrow.mk g) : True := by
  fail_if_success
    let _swapped :
        Arrow.mk (HomologicalComplex.extendMap f
            ComplexShape.embeddingDownNatToInt) ⟶
          Arrow.mk (HomologicalComplex.extendMap g
            ComplexShape.embeddingDownNatToInt) :=
      Arrow.homMk'
        (HomologicalComplex.extendMap _a.right
          ComplexShape.embeddingDownNatToInt)
        (HomologicalComplex.extendMap _a.left
          ComplexShape.embeddingDownNatToInt)
  trivial

-- Interfaces for the extension/cofiber comparison and its canonical transport.
#check HomologicalComplex.homotopyCofiber.extendIso
#check HomologicalComplex.homotopyCofiber.extendMap_descShortComplex
#check HomologicalComplex.homotopyCofiber.extendMap_mapArrowHom

end MathlibExtTest.Algebra.Homology.HomotopyCofiberDownNatQuasiIsoTests

end

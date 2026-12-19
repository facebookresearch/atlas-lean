/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.WeightedCoordinates
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift

/-!
# The original column shift of the negative-cyclic product

For $a+2=b$, column $i$ of weight $p+1$ and total degree $a$ is the same
original object as column $i+1$ of weight $p$ and total degree $b$.
Insert zero in the initial column and transport each later coefficient
through this equality. The internal and mixed maps preserve these
coordinate identifications.

The resulting morphism is the actual cochain map
$\mathsf{NC}(p+1)\to\mathsf{NC}(p)[2]$. The shift is even, so its
differential sign is $1$. Its composite with the shifted initial-weight
projection is zero.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex

universe u v

namespace CochainComplex.NegativeCyclic

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- **Equality of the shifted original column objects.**

When $a+2=b$, the original weight and degree pairs in columns $i$ and
$i+1$ agree.

Source: derived here. -/
def weightedColumnIso (K : ℤ → CochainComplex C ℤ) (p a b : ℤ)
    (hab : a + 2 = b) (i : ℕ) :
    weightedFamily K (p + 1) a i ≅ weightedFamily K p b (i + 1) :=
  eqToIso (congrArg (fun z : ℤ × ℤ => (K z.1).X z.2)
    (by
      apply Prod.ext <;> omega :
      ((p + 1) + (i : ℤ), a - 2 * (i : ℤ)) =
        (p + ((i + 1 : ℕ) : ℤ), b - 2 * ((i + 1 : ℕ) : ℤ))))

/-- **Internal compatibility of the column identification.**

The original internal differential commutes with the two successive
weight-degree identifications.

Source: derived here. -/
theorem weightedColumnIso_internal (K : ℤ → CochainComplex C ℤ)
    (p a b : ℤ) (hab : a + 2 = b) (i : ℕ) :
    weightedInternal K (p + 1) a i ≫
        (weightedColumnIso K p (a + 1) (b + 1) (by omega) i).hom =
      (weightedColumnIso K p a b hab i).hom ≫ weightedInternal K p b (i + 1) := by
  have h :
      ((p + 1) + (i : ℤ), a - 2 * (i : ℤ), a + 1 - 2 * (i : ℤ)) =
        (p + ((i + 1 : ℕ) : ℤ), b - 2 * ((i + 1 : ℕ) : ℤ),
          b + 1 - 2 * ((i + 1 : ℕ) : ℤ)) := by
    apply Prod.ext
    · omega
    · apply Prod.ext <;> omega
  dsimp only [weightedInternal, weightedFamily, weightedColumnIso, eqToIso]
  exact eqToHom_naturality (fun z : ℤ × ℤ × ℤ => (K z.1).d z.2.1 z.2.2) h

/-- **Mixed compatibility of the column identification.**

The original degree-$-1$ mixed component commutes with the column shift,
including its successor-weight transport.

Source: derived here. -/
theorem weightedColumnIso_mixed
    (K : ℤ → CochainComplex C ℤ)
    (ε : ∀ w : ℤ, Cochain (K w) (K (w + 1)) (-1))
    (p a b : ℤ) (hab : a + 2 = b) (i : ℕ) :
    weightedMixed K ε (p + 1) a i ≫
        (weightedColumnIso K p (a + 1) (b + 1) (by omega) (i + 1)).hom =
      (weightedColumnIso K p a b hab i).hom ≫ weightedMixed K ε p b (i + 1) := by
  let Z := {z : ℤ × ℤ × ℤ // z.2.1 + (-1 : ℤ) = z.2.2}
  let s : Z := ⟨((p + 1) + (i : ℤ), a - 2 * (i : ℤ),
    a + 1 - 2 * ((i + 1 : ℕ) : ℤ)), by omega⟩
  let t : Z := ⟨(p + ((i + 1 : ℕ) : ℤ), b - 2 * ((i + 1 : ℕ) : ℤ),
    b + 1 - 2 * (((i + 1 : ℕ) + 1 : ℕ) : ℤ)), by omega⟩
  have h : s = t := by
    apply Subtype.ext
    apply Prod.ext
    · dsimp [s, t]
      omega
    · apply Prod.ext <;> dsimp [s, t] <;> omega
  let f (z : Z) : (K z.val.1).X z.val.2.1 ⟶
      (K (z.val.1 + 1)).X z.val.2.2 :=
    (ε z.val.1).v z.val.2.1 z.val.2.2 z.property
  let c : (K ((p + ((i + 1 : ℕ) : ℤ)) + 1)).X
        (b + 1 - 2 * (((i + 1 : ℕ) + 1 : ℕ) : ℤ)) ⟶
      weightedFamily K p (b + 1) ((i + 1 : ℕ) + 1) :=
    eqToHom (congrArg
      (fun w : ℤ => (K w).X (b + 1 - 2 * (((i + 1 : ℕ) + 1 : ℕ) : ℤ)))
      (by omega : (p + ((i + 1 : ℕ) : ℤ)) + 1 =
        p + (((i + 1 : ℕ) + 1 : ℕ) : ℤ)))
  have hn := congrArg (fun m => m ≫ c) (eqToHom_naturality f h)
  simpa only [f, s, t, c, weightedMixed, weightedFamily, weightedColumnIso, eqToIso,
    Category.assoc, eqToHom_trans] using hn

section ProductShift

variable (K : ℤ → CochainComplex C ℤ) (p : ℤ)
  [∀ n : ℤ, HasProduct (weightedFamily K (p + 1) n)]
  [∀ n : ℤ, HasProduct (weightedFamily K p n)]

/-- **Column insertion on the original products.**

The initial output coordinate is zero. Output column $i+1$ is the original
input column $i$ under the weight-degree identification.

Source: derived here. -/
def weightedColumnShiftMap (a b : ℤ) (hab : a + 2 = b) :
    ∏ᶜ weightedFamily K (p + 1) a ⟶ ∏ᶜ weightedFamily K p b :=
  Pi.lift (fun i => match i with
    | 0 => 0
    | j + 1 => Pi.π (weightedFamily K (p + 1) a) j ≫
        (weightedColumnIso K p a b hab j).hom)

/-- **Zero initial column of the shift map.**

The inserted first coordinate is exactly zero.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem weightedColumnShiftMap_π_zero (a b : ℤ) (hab : a + 2 = b) :
    weightedColumnShiftMap K p a b hab ≫ Pi.π (weightedFamily K p b) 0 = 0 :=
  Pi.lift_comp_π _ _

/-- **Successor column of the shift map.**

The next output column reads the preceding input through the original
weight-degree isomorphism.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem weightedColumnShiftMap_π_succ (a b : ℤ) (hab : a + 2 = b) (i : ℕ) :
    weightedColumnShiftMap K p a b hab ≫ Pi.π (weightedFamily K p b) (i + 1) =
      Pi.π (weightedFamily K (p + 1) a) i ≫ (weightedColumnIso K p a b hab i).hom :=
  Pi.lift_comp_π _ _

/-- **Column insertion and the product differential.**

The internal and mixed coordinate compatibilities give the actual
differential square for the two-degree column shift.

Source: derived here. -/
theorem weightedColumnShiftMap_comm
    (ε : ∀ w : ℤ, Cochain (K w) (K (w + 1)) (-1))
    (a b : ℤ) (hab : a + 2 = b) :
    weightedColumnShiftMap K p a b hab ≫
        bandedDifferential (weightedFamily K p) (weightedInternal K p)
          (weightedMixed K ε p) b =
      bandedDifferential (weightedFamily K (p + 1)) (weightedInternal K (p + 1))
        (weightedMixed K ε (p + 1)) a ≫
          weightedColumnShiftMap K p (a + 1) (b + 1) (by omega) := by
  apply Pi.hom_ext
  intro i
  cases i with
  | zero =>
      rw [Category.assoc, bandedDifferential_comp_π]
      change weightedColumnShiftMap K p a b hab ≫
          (Pi.π (weightedFamily K p b) 0 ≫ weightedInternal K p b 0) = _
      rw [← Category.assoc, weightedColumnShiftMap_π_zero, CategoryTheory.Limits.zero_comp,
        Category.assoc, weightedColumnShiftMap_π_zero, CategoryTheory.Limits.comp_zero]
  | succ i =>
      rw [Category.assoc, bandedDifferential_comp_π, Category.assoc,
        weightedColumnShiftMap_π_succ]
      change weightedColumnShiftMap K p a b hab ≫
          (Pi.π (weightedFamily K p b) (i + 1) ≫ weightedInternal K p b (i + 1) +
            Pi.π (weightedFamily K p b) i ≫ weightedMixed K ε p b i) = _
      have hrow :
          weightedColumnShiftMap K p a b hab ≫
            (Pi.π (weightedFamily K p b) (i + 1) ≫ weightedInternal K p b (i + 1) +
              Pi.π (weightedFamily K p b) i ≫ weightedMixed K ε p b i) =
            (Pi.π (weightedFamily K (p + 1) a) i ≫
              (weightedColumnIso K p a b hab i).hom) ≫ weightedInternal K p b (i + 1) +
              (weightedColumnShiftMap K p a b hab ≫ Pi.π (weightedFamily K p b) i) ≫
                weightedMixed K ε p b i := by
        rw [Preadditive.comp_add]
        congr 1
        · rw [← Category.assoc, weightedColumnShiftMap_π_succ]
        · exact (Category.assoc _ _ _).symm
      rw [hrow]
      cases i with
      | zero =>
          rw [weightedColumnShiftMap_π_zero, CategoryTheory.Limits.zero_comp, add_zero]
          calc
            _ = Pi.π (weightedFamily K (p + 1) a) 0 ≫
                ((weightedColumnIso K p a b hab 0).hom ≫
                  weightedInternal K p b 1) := Category.assoc _ _ _
            _ = Pi.π (weightedFamily K (p + 1) a) 0 ≫
                (weightedInternal K (p + 1) a 0 ≫
                  (weightedColumnIso K p (a + 1) (b + 1) (by omega) 0).hom) := by
              rw [← weightedColumnIso_internal]
            _ = (Pi.π (weightedFamily K (p + 1) a) 0 ≫
                weightedInternal K (p + 1) a 0) ≫
                  (weightedColumnIso K p (a + 1) (b + 1) (by omega) 0).hom :=
              (Category.assoc _ _ _).symm
            _ = (bandedDifferential (weightedFamily K (p + 1))
                (weightedInternal K (p + 1)) (weightedMixed K ε (p + 1)) a ≫
                  Pi.π (weightedFamily K (p + 1) (a + 1)) 0) ≫
                    (weightedColumnIso K p (a + 1) (b + 1) (by omega) 0).hom := by
              rw [bandedDifferential_comp_π]
            _ = _ := Category.assoc _ _ _
      | succ i =>
          rw [weightedColumnShiftMap_π_succ]
          calc
            _ = (Pi.π (weightedFamily K (p + 1) a) (i + 1) ≫
                weightedInternal K (p + 1) a (i + 1) +
                  Pi.π (weightedFamily K (p + 1) a) i ≫
                    weightedMixed K ε (p + 1) a i) ≫
                      (weightedColumnIso K p (a + 1) (b + 1) (by omega) (i + 1)).hom := by
              simp only [Preadditive.add_comp, Category.assoc]
              rw [← weightedColumnIso_internal, ← weightedColumnIso_mixed]
            _ = (bandedDifferential (weightedFamily K (p + 1))
                (weightedInternal K (p + 1)) (weightedMixed K ε (p + 1)) a ≫
                  Pi.π (weightedFamily K (p + 1) (a + 1)) (i + 1)) ≫
                    (weightedColumnIso K p (a + 1) (b + 1) (by omega) (i + 1)).hom := by
              rw [bandedDifferential_comp_π]
            _ = _ := Category.assoc _ _ _

end ProductShift

section CochainShift

variable (K : ℤ → CochainComplex C ℤ)
  (ε : ∀ w : ℤ, Cochain (K w) (K (w + 1)) (-1))
  (hc : ∀ w : ℤ, δ (-1) 0 (ε w) = 0)
  (hs : ∀ w : ℤ,
    (ε w).comp (ε (w + 1)) (show (-1 : ℤ) + -1 = -2 by omega) = 0)
  (p : ℤ) [∀ n : ℤ, HasProduct (weightedFamily K (p + 1) n)]
  [∀ n : ℤ, HasProduct (weightedFamily K p n)]

/-- **Actual native two-degree column-shift cochain map.**

Column insertion defines $\mathsf{NC}(p+1)\to\mathsf{NC}(p)[2]$ using the
native cochain shift. Its even shift sign is $1$.

Source: derived here. -/
def weightedColumnShiftHom : weightedProductComplex K ε hc hs (p + 1) ⟶
    (CochainComplex.shiftFunctor C (2 : ℤ)).obj (weightedProductComplex K ε hc hs p) where
  f a := weightedColumnShiftMap K p a (a + 2) rfl
  comm' a b hab := by
    change a + 1 = b at hab
    subst b
    change weightedColumnShiftMap K p a (a + 2) rfl ≫
        ((2 : ℤ).negOnePow •
          (weightedProductComplex K ε hc hs p).d (a + 2) ((a + 1) + 2)) =
      (weightedProductComplex K ε hc hs (p + 1)).d a (a + 1) ≫
        weightedColumnShiftMap K p (a + 1) ((a + 1) + 2) (by omega)
    rw [show (a + 1) + 2 = (a + 2) + 1 by omega]
    have hsign : (2 : ℤ).negOnePow = 1 := by decide
    simpa only [hsign, one_smul, weightedProductComplex_d] using
      weightedColumnShiftMap_comm K p ε a (a + 2) rfl

/-- **Component of the native column-shift map.**

The cochain-map component is the original zero-first-column product lift.

Source: derived here. -/
@[simp]
theorem weightedColumnShiftHom_f (a : ℤ) :
    (weightedColumnShiftHom K ε hc hs p).f a =
      weightedColumnShiftMap K p a (a + 2) rfl :=
  rfl

/-- **Zero initial readout after the native column shift.**

The column-shift map followed by the shifted initial-weight projection is
the zero cochain map.

Source: derived here. -/
theorem weightedColumnShiftHom_projection :
    weightedColumnShiftHom K ε hc hs p ≫
        (CochainComplex.shiftFunctor C (2 : ℤ)).map (weightedProjection K ε hc hs p) = 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  change weightedColumnShiftMap K p n (n + 2) rfl ≫
    weightedFirstProjection K p (n + 2) = 0
  dsimp only [weightedFirstProjection]
  rw [← Category.assoc, weightedColumnShiftMap_π_zero, CategoryTheory.Limits.zero_comp]

end CochainShift

section CoefficientNaturality

variable (K L : ℤ → CochainComplex C ℤ) (f : ∀ w : ℤ, K w ⟶ L w)

/-- **Original cochain maps and the column identification.**

The weight-degree isomorphism commutes with every original cochain-map
component.

Source: derived here. -/
theorem weightedColumnIso_naturality (p a b : ℤ) (hab : a + 2 = b) (i : ℕ) :
    (weightedColumnIso K p a b hab i).hom ≫ weightedMapFamily K L f p b (i + 1) =
      weightedMapFamily K L f (p + 1) a i ≫ (weightedColumnIso L p a b hab i).hom := by
  have h : ((p + 1) + (i : ℤ), a - 2 * (i : ℤ)) =
      (p + ((i + 1 : ℕ) : ℤ), b - 2 * ((i + 1 : ℕ) : ℤ)) := by
    apply Prod.ext <;> omega
  dsimp only [weightedColumnIso, weightedMapFamily, weightedFamily, eqToIso]
  exact (eqToHom_naturality (fun z : ℤ × ℤ => (f z.1).f z.2) h).symm

variable (p : ℤ)
  [∀ n : ℤ, HasProduct (weightedFamily K (p + 1) n)]
  [∀ n : ℤ, HasProduct (weightedFamily K p n)]
  [∀ n : ℤ, HasProduct (weightedFamily L (p + 1) n)]
  [∀ n : ℤ, HasProduct (weightedFamily L p n)]

/-- **Coefficient naturality of the original column insertion.**

The product of the original cochain-map components commutes with the
zero-first-column insertion and its successor readouts.

Source: derived here. -/
theorem weightedColumnShiftMap_naturality (a b : ℤ) (hab : a + 2 = b) :
    weightedColumnShiftMap K p a b hab ≫ Pi.map (weightedMapFamily K L f p b) =
      Pi.map (weightedMapFamily K L f (p + 1) a) ≫ weightedColumnShiftMap L p a b hab := by
  apply Pi.hom_ext
  intro i
  cases i with
  | zero =>
      rw [Category.assoc, Pi.map_π, ← Category.assoc, weightedColumnShiftMap_π_zero,
        CategoryTheory.Limits.zero_comp, Category.assoc, weightedColumnShiftMap_π_zero,
        CategoryTheory.Limits.comp_zero]
  | succ i =>
      calc
        _ = (Pi.π (weightedFamily K (p + 1) a) i ≫
            (weightedColumnIso K p a b hab i).hom) ≫
              weightedMapFamily K L f p b (i + 1) := by
          rw [Category.assoc, Pi.map_π, ← Category.assoc, weightedColumnShiftMap_π_succ]
        _ = Pi.π (weightedFamily K (p + 1) a) i ≫
            ((weightedColumnIso K p a b hab i).hom ≫
              weightedMapFamily K L f p b (i + 1)) := Category.assoc _ _ _
        _ = Pi.π (weightedFamily K (p + 1) a) i ≫
            (weightedMapFamily K L f (p + 1) a i ≫
              (weightedColumnIso L p a b hab i).hom) := by
          rw [weightedColumnIso_naturality]
        _ = (Pi.map (weightedMapFamily K L f (p + 1) a) ≫
            Pi.π (weightedFamily L (p + 1) a) i) ≫
              (weightedColumnIso L p a b hab i).hom := by
          rw [Pi.map_π, Category.assoc]
        _ = Pi.map (weightedMapFamily K L f (p + 1) a) ≫
            (weightedColumnShiftMap L p a b hab ≫
              Pi.π (weightedFamily L p b) (i + 1)) := by
          rw [weightedColumnShiftMap_π_succ, Category.assoc]
        _ = _ := (Category.assoc _ _ _).symm

/-- **Coefficient naturality of the native shifted cochain map.**

Compatible original mixed maps commute with the actual column-shift
cochain map and the native shift of their constructed product maps.

Source: derived here. -/
theorem weightedColumnShiftHom_naturality
    (ε : ∀ w : ℤ, Cochain (K w) (K (w + 1)) (-1))
    (η : ∀ w : ℤ, Cochain (L w) (L (w + 1)) (-1))
    (hc : ∀ w : ℤ, δ (-1) 0 (ε w) = 0)
    (hs : ∀ w : ℤ,
      (ε w).comp (ε (w + 1)) (show (-1 : ℤ) + -1 = -2 by omega) = 0)
    (hc' : ∀ w : ℤ, δ (-1) 0 (η w) = 0)
    (hs' : ∀ w : ℤ,
      (η w).comp (η (w + 1)) (show (-1 : ℤ) + -1 = -2 by omega) = 0)
    (hf : ∀ (w a b : ℤ) (h : a + (-1 : ℤ) = b),
      (ε w).v a b h ≫ (f (w + 1)).f b = (f w).f a ≫ (η w).v a b h) :
    weightedColumnShiftHom K ε hc hs p ≫
        (CochainComplex.shiftFunctor C (2 : ℤ)).map
          (weightedProductComplexMap K L ε η f hc hs hc' hs' hf p) =
      weightedProductComplexMap K L ε η f hc hs hc' hs' hf (p + 1) ≫
        weightedColumnShiftHom L η hc' hs' p := by
  apply HomologicalComplex.hom_ext
  intro n
  change weightedColumnShiftMap K p n (n + 2) rfl ≫
      Pi.map (weightedMapFamily K L f p (n + 2)) =
    Pi.map (weightedMapFamily K L f (p + 1) n) ≫
      weightedColumnShiftMap L p n (n + 2) rfl
  exact weightedColumnShiftMap_naturality K L f p n (n + 2) rfl

end CoefficientNaturality

end CochainComplex.NegativeCyclic

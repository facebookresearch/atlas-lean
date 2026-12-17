/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Injective.CohomologyModels

/-!
# **Finite composites of injective model maps**

A path $X_0\to\cdots\to X_n$ gives a composite of chosen descents with
the original composite augmented base. This cochain composite is
homotopic to the single descent of the source composite. Commuting
source squares give cochain homotopies, so every additive coefficient
functor retains the resulting homotopy and cohomology diagrams.

The functor $s$ is the degree-zero complex, and $\iota_X:s(X)\to P_X$ is the augmentation. For
$f:X\to Y$, $m_P(f):P_X\to P_Y$ denotes its chosen descent. Put $\mathcal M_P(X)=[P_X]$ and
$\mathcal H_{P,F}^n(X)=H^n(FP_X)$. The raw identity-base comparison is $b_{P,Q,X}$; its homotopy and
mapped-cohomology comparisons are $\theta_{P,Q}$ and $\theta_{P,Q,F}^n$. The maps $c_{P,F}^n$ and
$c_{P,F}^{\mathrm h}$ denote ordinary right-derived and homotopy computation charts. Coefficient
transformations are $\tau:F\to G$ and $\sigma:G\to H$.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v uD vD

namespace CategoryTheory.InjectiveResolution.Selected

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (P Q : ∀ X : C, InjectiveResolution X)

/-- **Source path.**
For abelian $C,D$, chosen families $P,Q$ and additive $F,G:C\to D$, take a path $X_i\to X_{i+1}$ and
$n\in\mathbb N$. The $n=0$ composites are identities.

$f_{n-1}\cdots f_0:X_0\to X_n$.

Source: derived here. -/
def sourcePath (X : ℕ → C) (f : ∀ n, X n ⟶ X (n + 1)) : ∀ n, X 0 ⟶ X n
  | 0 => 𝟙 _
  | n + 1 => sourcePath X f n ≫ f n

/-- **Cochain path.**
For abelian $C,D$, chosen families $P,Q$ and additive $F,G:C\to D$, take a path $X_i\to X_{i+1}$ and
$n\in\mathbb N$. The $n=0$ composites are identities.

$m_P(f_{n-1})\cdots m_P(f_0):P_{X_0}\to P_{X_n}$.

Source: derived here. -/
def cochainPath (X : ℕ → C) (f : ∀ n, X n ⟶ X (n + 1)) :
    ∀ n, (P (X 0)).cocomplex ⟶ (P (X n)).cocomplex
  | 0 => 𝟙 _
  | n + 1 => cochainPath P X f n ≫ cochainMap P (f n)

@[simp]
theorem sourcePath_zero (X : ℕ → C) (f : ∀ n, X n ⟶ X (n + 1)) :
    sourcePath X f 0 = 𝟙 _ := rfl

@[simp]
theorem cochainPath_zero (X : ℕ → C) (f : ∀ n, X n ⟶ X (n + 1)) :
    cochainPath P X f 0 = 𝟙 _ := rfl

/-- **Cochain path augmentation.**
For abelian $C,D$, chosen families $P,Q$ and additive $F,G:C\to D$, take a path $X_i\to X_{i+1}$ and
$n\in\mathbb N$. The $n=0$ composites are identities.

$m_P(f_{n-1})\cdots m_P(f_0)\iota_{X_0}=\iota_{X_n}s(f_{n-1}\cdots f_0)$.

Source: derived here. -/
@[reassoc]
theorem cochainPath_augmentation (X : ℕ → C) (f : ∀ n, X n ⟶ X (n + 1)) (n : ℕ) :
    (P (X 0)).ι ≫ cochainPath P X f n =
      (CochainComplex.single₀ C).map (sourcePath X f n) ≫ (P (X n)).ι := by
  induction n with
  | zero => simp only [cochainPath_zero, sourcePath_zero, Functor.map_id,
      Category.comp_id, Category.id_comp]
  | succ n ih =>
    change (P (X 0)).ι ≫ (cochainPath P X f n ≫ cochainMap P (f n)) =
      (CochainComplex.single₀ C).map (sourcePath X f n ≫ f n) ≫ (P (X (n + 1))).ι
    rw [← Category.assoc, ih, Category.assoc, cochainMap_augmentation,
      ← Category.assoc, ← (CochainComplex.single₀ C).map_comp]

/-- **Cochain path homotopy.**
For abelian $C,D$, chosen families $P,Q$ and additive $F,G:C\to D$, take a path $X_i\to X_{i+1}$ and
$n\in\mathbb N$. The $n=0$ composites are identities.

$m_P(f_{n-1}\cdots f_0)\simeq m_P(f_{n-1})\cdots m_P(f_0)$.

Source: derived here. -/
def cochainPathHomotopy (X : ℕ → C) (f : ∀ n, X n ⟶ X (n + 1)) (n : ℕ) :
    Homotopy (cochainMap P (sourcePath X f n)) (cochainPath P X f n) :=
  cochainMapHomotopy P _ _ (cochainPath_augmentation P X f n)

/-- **Quotient cochain path.**
For abelian $C,D$, chosen families $P,Q$ and additive $F,G:C\to D$, take a path $X_i\to X_{i+1}$ and
$n\in\mathbb N$. The $n=0$ composites are identities.

$[m_P(f_{n-1})\cdots m_P(f_0)]=\mathcal M_P(f_{n-1}\cdots f_0)$.

Source: derived here. -/
theorem quotient_cochainPath (X : ℕ → C) (f : ∀ n, X n ⟶ X (n + 1)) (n : ℕ) :
    (HomotopyCategory.quotient C (ComplexShape.up ℕ)).map (cochainPath P X f n) =
      (models P).map (sourcePath X f n) :=
  (HomotopyCategory.eq_of_homotopy _ _ (cochainPathHomotopy P X f n)).symm

/-- **Comparison finite path.**
For abelian $C,D$, chosen families $P,Q$ and additive $F,G:C\to D$, take a path $X_i\to X_{i+1}$ and
$n\in\mathbb N$. The $n=0$ composites are identities.

$\theta_{X_n}[m_P(f_{n-1})\cdots m_P(f_0)]=[m_Q(f_{n-1})\cdots m_Q(f_0)]\theta_{X_0}$.

Source: derived here. -/
@[reassoc]
theorem comparison_finitePath (X : ℕ → C) (f : ∀ n, X n ⟶ X (n + 1)) (n : ℕ) :
    (HomotopyCategory.quotient C (ComplexShape.up ℕ)).map (cochainPath P X f n) ≫
        (comparison P Q).hom.app (X n) =
      (comparison P Q).hom.app (X 0) ≫
        (HomotopyCategory.quotient C (ComplexShape.up ℕ)).map (cochainPath Q X f n) := by
  rw [quotient_cochainPath, quotient_cochainPath]
  exact (comparison P Q).hom.naturality (sourcePath X f n)

/-- **Source square homotopy.**
For abelian $C,D$, chosen families $P,Q$ and additive $F,G:C\to D$, take a path $X_i\to X_{i+1}$ and
$n\in\mathbb N$. The $n=0$ composites are identities. The source maps $f:X\to Y$, $g:X\to Z$,
$h:Y\to W$, $k:Z\to W$ satisfy $hf=kg$.

$hf=kg\Longrightarrow m_P(h)m_P(f)\simeq m_P(k)m_P(g)$.

Source: derived here. -/
def sourceSquareHomotopy {X Y Z W : C} (f : X ⟶ Y) (g : X ⟶ Z)
    (h : Y ⟶ W) (k : Z ⟶ W) (s : f ≫ h = g ≫ k) :
    Homotopy (cochainMap P f ≫ cochainMap P h) (cochainMap P g ≫ cochainMap P k) := by
  apply InjectiveResolution.descHomotopy (f ≫ h)
  · simp only [Category.assoc, cochainMap_augmentation_assoc, cochainMap_augmentation,
      ← (CochainComplex.single₀ C).map_comp]
  · rw [s]
    simp only [Category.assoc, cochainMap_augmentation_assoc, cochainMap_augmentation,
      ← (CochainComplex.single₀ C).map_comp]

variable {D : Type uD} [Category.{vD} D] [Abelian D]
variable (F : C ⥤ D) [F.Additive]

/-- **Coefficient finite path.**
For abelian $C,D$, chosen families $P,Q$ and additive $F,G:C\to D$, take a path $X_i\to X_{i+1}$ and
$n\in\mathbb N$. The $n=0$ composites are identities.

$[F(m_P(f_{n-1})\cdots m_P(f_0))]=\mathcal M_{P,F}(f_{n-1}\cdots f_0)$.

Source: derived here. -/
theorem coefficient_finitePath (X : ℕ → C) (f : ∀ n, X n ⟶ X (n + 1)) (n : ℕ) :
    (HomotopyCategory.quotient D (ComplexShape.up ℕ)).map
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map (cochainPath P X f n)) =
      (coefficientModels P F).map (sourcePath X f n) := by
  rw [coefficientModels_map]
  exact (HomotopyCategory.eq_of_homotopy _ _
    (F.mapHomotopy (cochainPathHomotopy P X f n))).symm

/-- **Cohomology finite path.**
For abelian $C,D$, chosen families $P,Q$ and additive $F,G:C\to D$, take a path $X_i\to X_{i+1}$ and
$n\in\mathbb N$. The $n=0$ composites are identities.

$H^m(F(m_P(f_{n-1})\cdots m_P(f_0)))=\mathcal H_{P,F}^m(f_{n-1}\cdots f_0)$.

Source: derived here. -/
theorem cohomology_finitePath (X : ℕ → C) (f : ∀ n, X n ⟶ X (n + 1)) (m n : ℕ) :
    HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map (cochainPath P X f n)) m =
      (cohomologyModels P F m).map (sourcePath X f n) :=
  ((F.mapHomotopy (cochainPathHomotopy P X f n)).homologyMap_eq m).symm

/-- **Cohomology source square.**
For abelian $C,D$, chosen families $P,Q$ and additive $F,G:C\to D$, take a path $X_i\to X_{i+1}$ and
$n\in\mathbb N$. The $n=0$ composites are identities. The source maps $f:X\to Y$, $g:X\to Z$,
$h:Y\to W$, $k:Z\to W$ satisfy $hf=kg$.

$hf=kg\Longrightarrow\mathcal H^n(h)\mathcal H^n(f)=\mathcal H^n(k)\mathcal H^n(g)$.

Source: derived here. -/
@[reassoc]
theorem cohomology_sourceSquare {X Y Z W : C} (f : X ⟶ Y) (g : X ⟶ Z)
    (h : Y ⟶ W) (k : Z ⟶ W) (s : f ≫ h = g ≫ k) (n : ℕ) :
    (cohomologyModels P F n).map f ≫ (cohomologyModels P F n).map h =
      (cohomologyModels P F n).map g ≫ (cohomologyModels P F n).map k := by
  have e := (F.mapHomotopy (sourceSquareHomotopy P f g h k s)).homologyMap_eq n
  simpa only [Functor.map_comp, HomologicalComplex.homologyMap_comp] using! e

/-- **Finite path coefficient.**
For abelian $C,D$, chosen families $P,Q$ and additive $F,G:C\to D$, take a path $X_i\to X_{i+1}$ and
$n\in\mathbb N$. The $n=0$ composites are identities.

$\tau(P_{X_n})F(m_P(f_{n-1})\cdots m_P(f_0))=G(m_P(f_{n-1})\cdots m_P(f_0))\tau(P_{X_0})$.

Source: derived here. -/
@[reassoc]
theorem finitePath_coefficient {G : C ⥤ D} [G.Additive] (τ : F ⟶ G)
    (X : ℕ → C) (f : ∀ n, X n ⟶ X (n + 1)) (n : ℕ) :
    (F.mapHomologicalComplex (ComplexShape.up ℕ)).map (cochainPath P X f n) ≫
        (τ.mapHomologicalComplex (ComplexShape.up ℕ)).app (P (X n)).cocomplex =
      (τ.mapHomologicalComplex (ComplexShape.up ℕ)).app (P (X 0)).cocomplex ≫
        (G.mapHomologicalComplex (ComplexShape.up ℕ)).map (cochainPath P X f n) :=
  (τ.mapHomologicalComplex (ComplexShape.up ℕ)).naturality (cochainPath P X f n)

end CategoryTheory.InjectiveResolution.Selected

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.DegreewiseSplitConnectingDiagrams
public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitExact
public import MathlibExt.Algebra.Homology.HomologicalComplex.SplittingShift
public import MathlibExt.Algebra.Homology.ZeroDifferentialHomology
public import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Data.ZMod.Basic

/-!
# A nonzero identity-cone connecting readout under tensor coefficients

Let \(C=\operatorname{Mod}_{\mathbb Z}\), \(U=\mathbb Z\), and let \(X\)
be the original zero-differential cochain complex with term \(U\) in every
integer degree. Use the native rotated identity-cone short complex
\(X\to\operatorname{Cone}(1_X)\to X[1]\), with its native degreewise
splittings and signs. The middle complex has the native identity-cone
contracting homotopy.

For \(F(-)=(-)\otimes_{\mathbb Z}\mathbb Z/4\), the actual mapped
connecting readout in every degree is invertible and nonzero. The native
scalar-two coefficient transformation is nonzero on its source, has square
zero, and commutes with that readout. One application gives a nonzero map;
a second application kills it. These are the actual native connecting maps,
not an assumed equality with \(F(\delta)\) or a replacement cone model.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory HomologicalComplex
open CochainComplex

namespace MathlibExtTest.IdentityConeTensorConnecting

private abbrev C := ModuleCat.{0} ℤ
private abbrev U : C := ModuleCat.of ℤ ℤ
private abbrev T : C := ModuleCat.of ℤ (ZMod 4)

/-- **The original zero-differential integer cochain complex.** Let \(X_n=U\)
for every integer \(n\), with all differentials zero. This is concrete native
complex data, with no assumed convergence or homology model.

Source: derived here. -/
def X : CochainComplex C ℤ where
  X := fun _ => U
  d := fun _ _ => 0
  shape := by intro i j h; rfl
  d_comp_d' := by intro i j k hij hjk; simp

/-- **The actual rotated identity-cone short complex.** Use the native sequence
\(S=(X\to\operatorname{Cone}(1_X)\to X[1])\), with the original native
rotated-triangle maps and signs. Its degreewise splitting is native cone data.

Source: derived here. -/
abbrev S : ShortComplex (CochainComplex C ℤ) :=
  mappingCone.triangleRotateShortComplex (𝟙 X)

private def degreeSplitting (n : ℤ) :
    (S.map (HomologicalComplex.eval C (ComplexShape.up ℤ) n)).Splitting :=
  mappingCone.triangleRotateShortComplexSplitting (𝟙 X) n

private def sourceA : HomologicalComplex.Splitting S.X₁ :=
  Splitting.ofZero (by intro i j; rfl)

private def sourceB : HomologicalComplex.Splitting S.X₂ :=
  Splitting.ofHomotopyIdZero (mappingCone.homotopyToZeroOfId X)

private def sourceC : HomologicalComplex.Splitting S.X₃ := sourceA.cochainShift 1

private theorem middle_homology_zero (n : ℤ) : IsZero (S.X₂.homology n) := by
  rw [IsZero.iff_id_eq_zero]
  have h := (mappingCone.homotopyToZeroOfId X).homologyMap_eq n
  simpa only [homologyMap_id, homologyMap_zero] using h

private theorem shifted_zero_differentials (i j : ℤ) : S.X₃.d i j = 0 := by
  change (X⟦(1 : ℤ)⟧).d i j = 0
  rw [CochainComplex.shiftFunctor_obj_d']
  simp [X]

private def outerHomologyUnitIso (n : ℤ) : S.X₃.homology n ≅ U :=
  zeroDifferentialHomologyIso S.X₃ n shifted_zero_differentials

/-- **The native right-tensor coefficient functor.** Let
\(F(M)=M\otimes_{\mathbb Z}T\), with \(T=\mathbb Z/4\), using the original
native coefficient-to-tensor-functor construction.

Source: derived here. -/
abbrev F : C ⥤ C := (tensoringRight C).obj T

private def unitTensorIso : F.obj U ≅ T := λ_ T

private theorem torsion_id_ne_zero : (𝟙 T : T ⟶ T) ≠ 0 := by
  intro h
  have hx := congrArg (fun f : T ⟶ T => f.hom (1 : ZMod 4)) h
  change (1 : ZMod 4) = 0 at hx
  exact (by decide : (1 : ZMod 4) ≠ 0) hx

private def connectingSourceIso (n : ℤ) : F.obj (S.X₃.homology n) ≅ T :=
  F.mapIso (outerHomologyUnitIso n) ≪≫ unitTensorIso

private theorem connecting_source_id_ne_zero (n : ℤ) :
    (𝟙 (F.obj (S.X₃.homology n)) : F.obj (S.X₃.homology n) ⟶ _) ≠ 0 := by
  intro h
  apply torsion_id_ne_zero
  calc
    𝟙 T = (connectingSourceIso n).inv ≫ (connectingSourceIso n).hom :=
      (connectingSourceIso n).inv_hom_id.symm
    _ = (connectingSourceIso n).inv ≫ (𝟙 _ ≫ (connectingSourceIso n).hom) := by
      rw [Category.id_comp]
    _ = 0 := by rw [h, zero_comp, comp_zero]

/-- **The actual coefficient connecting readout.** For every integer \(n\),
use the native mapped short exact sequence and the original outer canonical
homology comparisons to define
\(d_n:F(H_n(X[1]))\to F(H_{n+1}(X))\). The native relation is \(n+1\).

Source: derived here. -/
abbrev connecting (n : ℤ) : F.obj (S.X₃.homology n) ⟶ F.obj (S.X₁.homology (n + 1)) :=
  degreewiseSplitCoefficientConnecting degreeSplitting sourceA sourceC F n (n + 1) rfl

private theorem connecting_isIso (n : ℤ) : IsIso (connecting n) :=
  degreewiseSplitCoefficientConnecting_isIso degreeSplitting sourceA sourceB sourceC F
    n (n + 1) rfl (middle_homology_zero n) (middle_homology_zero (n + 1))

/-- **Every actual tensor connecting readout is nonzero.** For the original
native identity-cone sequence, \(d_n\ne0\) for every integer \(n\).
The native middle-homology zeros make it invertible, and the original
\(F(H_n(X[1]))\cong T\) supplies the nonzero source identity.

Source: derived here. -/
theorem connecting_ne_zero (n : ℤ) : connecting n ≠ 0 := by
  intro h
  letI := connecting_isIso n
  apply connecting_source_id_ne_zero n
  calc
    𝟙 _ = connecting n ≫ inv (connecting n) := (IsIso.hom_inv_id _).symm
    _ = 0 := by rw [h, zero_comp]

/-- **The actual native mapped connecting map is itself nonzero.** For the
given tensor \(F\), native degreewise split sequence, and every \(n\), the
actual \(\delta_F:H_n(F(X[1]))\to H_{n+1}(F(X))\) is nonzero. The proof
uses the original canonical factors of \(d_n\), without a proposed \(F(\delta)\) equality.

Source: derived here. -/
theorem mapped_delta_ne_zero (n : ℤ) :
    (mappedDegreewiseSplitShortExact degreeSplitting F).δ n (n + 1) rfl ≠ 0 := by
  intro h
  apply connecting_ne_zero n
  change (sourceC.mapHomologyIso F n).inv ≫
    (mappedDegreewiseSplitShortExact degreeSplitting F).δ n (n + 1) rfl ≫
      (sourceA.mapHomologyIso F (n + 1)).hom = 0
  rw [h, zero_comp, comp_zero]

private def coefficientTwo : T ⟶ T := 2 • 𝟙 T

private theorem coefficientTwo_ne_zero : coefficientTwo ≠ 0 := by
  intro h
  have hx := congrArg (fun f : T ⟶ T => f.hom (1 : ZMod 4)) h
  change (2 : ℕ) • (1 : ZMod 4) = 0 at hx
  rw [nsmul_eq_mul, mul_one] at hx
  exact (by decide : (2 : ZMod 4) ≠ 0) hx

private theorem coefficientTwo_square : coefficientTwo ≫ coefficientTwo = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (2 : ℕ) • ((2 : ℕ) • x) = 0
  rw [nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc,
    show (2 : ZMod 4) * 2 = 0 by decide, zero_mul]

/-- **The original noninvertible scalar-two coefficient.** The actual native
natural transformation \(\tau:F\to F\) is induced by multiplication by
two on \(T=\mathbb Z/4\) through the existing tensor coefficient functor.

Source: derived here. -/
def tau : F ⟶ F := (tensoringRight C).map coefficientTwo

private theorem tau_unit_ne_zero : tau.app U ≠ 0 := by
  intro h
  have hn : tau.app U ≫ unitTensorIso.hom = unitTensorIso.hom ≫ coefficientTwo := by
    change U ◁ coefficientTwo ≫ (λ_ T).hom = (λ_ T).hom ≫ coefficientTwo
    exact leftUnitor_naturality coefficientTwo
  apply coefficientTwo_ne_zero
  apply (cancel_epi unitTensorIso.hom).mp
  rw [← hn, h, zero_comp, comp_zero]

private theorem tau_source_ne_zero (n : ℤ) : tau.app (S.X₃.homology n) ≠ 0 := by
  intro h
  apply tau_unit_ne_zero
  apply (cancel_epi (F.map (outerHomologyUnitIso n).hom)).mp
  rw [tau.naturality (outerHomologyUnitIso n).hom, h, zero_comp, comp_zero]

/-- **The actual scalar-two coefficient has square zero and is noninvertible.**
For the original native \(F,\tau\), one has \(\tau^2=0\) and \(\tau\ne0\).
The nonzero unit component supplies the obstruction to invertibility.

Source: derived here. -/
theorem tau_square_nontrivial : tau ≫ tau = 0 ∧ tau ≠ 0 ∧ ¬ IsIso tau := by
  have hs : tau ≫ tau = 0 := by
    rw [tau, ← Functor.map_comp, coefficientTwo_square, Functor.map_zero]
  have hn : tau ≠ 0 := by
    intro h
    exact tau_unit_ne_zero (congrArg (fun t : F ⟶ F => t.app U) h)
  refine ⟨hs, hn, ?_⟩
  intro h
  letI := h
  apply hn
  apply (cancel_epi tau).mp
  rw [hs, comp_zero]

/-- **The noninvertible coefficient commutes with the actual connecting readout.**
For every \(n\), the original \(\tau\) components on the two source
homology objects satisfy \(d_n\tau_{H_n(X[1])}=\tau_{H_{n+1}(X)}d_n\),
as an equality of the actual native coefficient/readout routes.

Source: derived here. -/
theorem tau_connecting_square (n : ℤ) :
    tau.app (S.X₃.homology n) ≫ connecting n =
      connecting n ≫ tau.app (S.X₁.homology (n + 1)) :=
  degreewiseSplitCoefficientConnecting_naturality degreeSplitting sourceA sourceC
    F F tau n (n + 1) rfl

/-- **One scalar-two coefficient application retains a nonzero connecting map.**
For every \(n\), \(d_n\tau_{H_n(X[1])}\ne0\). Its source coefficient
is nonzero, and the actual native connecting readout is invertible.

Source: derived here. -/
theorem tau_connecting_ne_zero (n : ℤ) : tau.app (S.X₃.homology n) ≫ connecting n ≠ 0 := by
  intro h
  letI := connecting_isIso n
  apply tau_source_ne_zero n
  apply (cancel_mono (connecting n)).mp
  rw [h, zero_comp]

/-- **A second scalar-two application kills the nonzero connecting coefficient map.**
For the actual \(S,F,\tau,d_n\), the first coefficient map is nonzero but
\(\tau_{H_{n+1}(X)}d_n\tau_{H_n(X[1])}=0\). The original naturality
square and the actual coefficient square-zero identity prove the annihilation.

Source: derived here. -/
theorem tau_connecting_second_zero (n : ℤ) :
    (tau.app (S.X₃.homology n) ≫ connecting n) ≫
        tau.app (S.X₁.homology (n + 1)) = 0 := by
  have hs : tau.app (S.X₃.homology n) ≫ tau.app (S.X₃.homology n) = 0 := by
    exact congrArg (fun t : F ⟶ F => t.app (S.X₃.homology n)) tau_square_nontrivial.1
  rw [Category.assoc, ← tau_connecting_square, ← Category.assoc, hs, zero_comp]

end MathlibExtTest.IdentityConeTensorConnecting

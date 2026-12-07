/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.GaugeEndomorphisms

/-!
# Actual induced coefficient connections on A-linear Hom modules

For two D-connections, the operator on an A-linear map f is
∇_N f−f ∇_M. The two D(a)-terms cancel, earning A-linearity
of the result. Its ground linearity and module Leibniz rule
construct the actual coefficient connection on Hom_A(M,N).
Evaluation and composition retain their original native maps.
-/

@[expose] public noncomputable section

attribute [local instance] SMulCommClass.symm

universe u v w w' w''

namespace ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Induced

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]
  {M : Type w} [AddCommGroup M] [Module k M] [Module A M]
  [SMulCommClass k A M] [IsScalarTower k A M]
  {N : Type w'} [AddCommGroup N] [Module k N] [Module A N]
  [SMulCommClass k A N] [IsScalarTower k A N]

/-- The actual induced Hom derivative is earned to be A-linear. -/
def homDerivative (D : Derivation k A A) (cM : CoefficientConnection k A M D)
    (cN : CoefficientConnection k A N D) (f : M →ₗ[A] N) : M →ₗ[A] N where
  toFun m := cN.map (f m) - f (cM.map m)
  map_add' m n := by simp only [map_add]; abel
  map_smul' a m := by
    rw [f.map_smul, cN.leibniz, cM.leibniz, map_add, f.map_smul, f.map_smul, smul_sub]
    abel

/-- The literal coefficient formula retains both connection maps. -/
@[simp]
theorem homDerivative_apply (D : Derivation k A A) (cM : CoefficientConnection k A M D)
    (cN : CoefficientConnection k A N D) (f : M →ₗ[A] N) (m : M) :
    homDerivative k A D cM cN f m = cN.map (f m) - f (cM.map m) := rfl

/-- The actual Hom derivative gives a ground-linear coefficient map with the earned module Leibniz rule. -/
def homConnection (D : Derivation k A A) (cM : CoefficientConnection k A M D)
    (cN : CoefficientConnection k A N D) : CoefficientConnection k A (M →ₗ[A] N) D where
  map :=
    { toFun := homDerivative k A D cM cN
      map_add' f g := by
        ext m
        change cN.map (f m + g m) - (f (cM.map m) + g (cM.map m)) =
          (cN.map (f m) - f (cM.map m)) + (cN.map (g m) - g (cM.map m))
        rw [map_add]
        abel
      map_smul' r f := by
        ext m
        change cN.map (r • f m) - r • f (cM.map m) =
          r • (cN.map (f m) - f (cM.map m))
        rw [map_smul, smul_sub] }
  leibniz a f := by
    ext m
    change cN.map (a • f m) - a • f (cM.map m) =
      D a • f m + a • (cN.map (f m) - f (cM.map m))
    rw [cN.leibniz, smul_sub]
    abel

/-- The constructed Hom connection has its actual coefficient formula. -/
@[simp]
theorem homConnection_apply (D : Derivation k A A) (cM : CoefficientConnection k A M D)
    (cN : CoefficientConnection k A N D) (f : M →ₗ[A] N) (m : M) :
    (homConnection k A D cM cN).map f m = cN.map (f m) - f (cM.map m) := rfl

/-- The existing endomorphism derivative is exactly the endomorphism instance of the induced Hom connection. -/
theorem homConnection_endDerivative (D : Derivation k A A)
    (c : CoefficientConnection k A M D) (f : M →ₗ[A] M) :
    (homConnection k A D c c).map f = Gauge.endDerivative k A D c f :=
  LinearMap.ext (fun _ => rfl)

/-- Evaluation obeys the actual induced connection equation. -/
theorem evaluation (D : Derivation k A A) (cM : CoefficientConnection k A M D)
    (cN : CoefficientConnection k A N D) (f : M →ₗ[A] N) (m : M) :
    (homConnection k A D cM cN).map f m + f (cM.map m) = cN.map (f m) := by
  rw [homConnection_apply, sub_add_cancel]

variable {P : Type w''} [AddCommGroup P] [Module k P] [Module A P]
  [SMulCommClass k A P] [IsScalarTower k A P]

/-- Composition obeys the actual Hom connection product rule. -/
theorem composition (D : Derivation k A A) (cM : CoefficientConnection k A M D)
    (cN : CoefficientConnection k A N D) (cP : CoefficientConnection k A P D)
    (f : M →ₗ[A] N) (g : N →ₗ[A] P) :
    (homConnection k A D cM cP).map (g.comp f) =
      ((homConnection k A D cN cP).map g).comp f +
        g.comp ((homConnection k A D cM cN).map f) := by
  ext m
  change cP.map (g (f m)) - g (f (cM.map m)) =
    (cP.map (g (f m)) - g (cN.map (f m))) + g (cN.map (f m) - f (cM.map m))
  rw [map_sub]
  abel

end ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Induced

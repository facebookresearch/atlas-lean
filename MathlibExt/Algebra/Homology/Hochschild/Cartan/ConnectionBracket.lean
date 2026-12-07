/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.CoefficientConnection

/-!
# Brackets and curvature of actual coefficient connections

The commutator of a D-connection and an E-connection satisfies the
module Leibniz rule along [D,E]. This follows by expanding the two
given module Leibniz equations. Differences of connections along
the same derivation are A-linear. Consequently the discrepancy
between the earned bracket connection and any chosen [D,E]-connection
is an actual A-linear curvature map; its vanishing is not assumed.
-/

@[expose] public noncomputable section

open scoped TensorProduct

universe u v w

namespace ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]
  (M : Type w) [AddCommGroup M] [Module k M] [Module A M]
  [SMulCommClass k A M] [IsScalarTower k A M]

/-- The actual commutator connection is earned from the two module Leibniz laws. -/
def bracket (D E : Derivation k A A)
    (c : CoefficientConnection k A M D) (e : CoefficientConnection k A M E) :
    CoefficientConnection k A M ⁅D, E⁆ where
  map := c.map.comp e.map - e.map.comp c.map
  leibniz a m := by
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, c.leibniz, e.leibniz,
      map_add, Derivation.commutator_apply, sub_smul, smul_sub]
    abel

/-- The bracket connection has its original coefficient commutator as its actual map. -/
theorem bracket_map (D E : Derivation k A A)
    (c : CoefficientConnection k A M D) (e : CoefficientConnection k A M E) :
    (bracket k A M D E c e).map = c.map.comp e.map - e.map.comp c.map := rfl

/-- The difference of two connections along the same derivation is A-linear. -/
def difference (D : Derivation k A A)
    (c e : CoefficientConnection k A M D) : M →ₗ[A] M where
  toFun m := c.map m - e.map m
  map_add' m n := by simp only [map_add]; abel
  map_smul' a m := by
    rw [c.leibniz, e.leibniz, smul_sub]
    abel

/-- Restriction of the A-linear difference retains the exact coefficient maps. -/
theorem difference_restrictScalars (D : Derivation k A A)
    (c e : CoefficientConnection k A M D) :
    (difference k A M D c e).restrictScalars k = c.map - e.map :=
  LinearMap.ext (fun _ => rfl)

/-- Adding an A-linear endomorphism gives another actual connection along the same D. -/
def addEnd (D : Derivation k A A) (c : CoefficientConnection k A M D) (t : M →ₗ[A] M) :
    CoefficientConnection k A M D where
  map := c.map + t.restrictScalars k
  leibniz a m := by
    simp only [LinearMap.add_apply, c.leibniz, LinearMap.restrictScalars_apply, map_smul,
      smul_add]
    abel

/-- The added endomorphism is exactly the difference from the original connection. -/
theorem addEnd_difference (D : Derivation k A A) (c : CoefficientConnection k A M D)
    (t : M →ₗ[A] M) : difference k A M D (addEnd k A M D c t) c = t := by
  ext m
  change c.map m + t m - c.map m = t m
  abel

/-- The actual curvature is the A-linear discrepancy from a specified bracket connection. -/
def curvature (D E : Derivation k A A)
    (c : CoefficientConnection k A M D) (e : CoefficientConnection k A M E)
    (r : CoefficientConnection k A M ⁅D, E⁆) : M →ₗ[A] M :=
  difference k A M ⁅D, E⁆ (bracket k A M D E c e) r

/-- Curvature's ground-linear map is the literal coefficient commutator minus the chosen map. -/
theorem curvature_restrictScalars (D E : Derivation k A A)
    (c : CoefficientConnection k A M D) (e : CoefficientConnection k A M E)
    (r : CoefficientConnection k A M ⁅D, E⁆) :
    (curvature k A M D E c e r).restrictScalars k =
      c.map.comp e.map - e.map.comp c.map - r.map :=
  LinearMap.ext (fun _ => rfl)

/-- Curvature commutes with the actual algebra action on coefficients. -/
theorem curvature_smul (D E : Derivation k A A)
    (c : CoefficientConnection k A M D) (e : CoefficientConnection k A M E)
    (r : CoefficientConnection k A M ⁅D, E⁆) (a : A) (m : M) :
    curvature k A M D E c e r (a • m) = a • curvature k A M D E c e r m :=
  (curvature k A M D E c e r).map_smul a m

end ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection

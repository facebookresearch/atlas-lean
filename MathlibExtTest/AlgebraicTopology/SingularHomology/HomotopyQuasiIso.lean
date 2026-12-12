/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.HomotopyQuasiIso
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Topology.Homotopy.Contractible

/-!
# Tests for quasi-isomorphisms of singular chain complexes
-/

open CategoryTheory AlgebraicTopology

-- The identity homotopy equivalence induces a quasi-isomorphism of rational singular chains.
example (X : Type) [TopologicalSpace X] :
    QuasiIso (((singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)).map
      (TopCat.ofHom (ContinuousMap.HomotopyEquiv.refl X).toFun)) :=
  quasiIso_singularChainMap_of_homotopyEquiv _ _ _

-- A contractible space has the integral singular chains of a point, up to quasi-isomorphism.
example (X : Type) [TopologicalSpace X] [ContractibleSpace X] :
    QuasiIso (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom (ContractibleSpace.hequiv_unit X).some.toFun)) :=
  quasiIso_singularChainMap_of_homotopyEquiv _ _ _

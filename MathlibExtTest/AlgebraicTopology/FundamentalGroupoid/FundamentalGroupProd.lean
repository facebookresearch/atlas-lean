/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.FundamentalGroupoid.FundamentalGroupProd

@[expose] public section

namespace MathlibExtTest.AlgebraicTopology.FundamentalGroupoid.FundamentalGroupProd

open FundamentalGroup

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

-- The isomorphism sends the class of a product loop to the pair of classes of its factors.
example (x : X) (y : Y) (g : Path x x) (h : Path y y) :
    prodMulEquiv x y (fromPath (Path.Homotopic.Quotient.mk (g.prod h))) =
      (fromPath (Path.Homotopic.Quotient.mk g), fromPath (Path.Homotopic.Quotient.mk h)) := by
  rw [← prodMulEquiv_symm_mk, MulEquiv.apply_symm_apply]

-- Its components are the homomorphisms induced by the two projections.
example (x : X) (y : Y) (p : FundamentalGroup (X × Y) (x, y)) :
    prodMulEquiv x y p = (map (ContinuousMap.fst) (x, y) p, map (ContinuousMap.snd) (x, y) p) :=
  Prod.ext (prodMulEquiv_apply_fst x y p) (prodMulEquiv_apply_snd x y p)

-- It respects products of loops.
example (x : X) (y : Y) (p q : FundamentalGroup (X × Y) (x, y)) :
    prodMulEquiv x y (p * q) = prodMulEquiv x y p * prodMulEquiv x y q :=
  map_mul _ p q

-- If both factors have trivial fundamental groups, so does the product.
example (x : X) (y : Y) [Subsingleton (FundamentalGroup X x)]
    [Subsingleton (FundamentalGroup Y y)] : Subsingleton (FundamentalGroup (X × Y) (x, y)) :=
  (prodMulEquiv x y).toEquiv.subsingleton

-- Iterated products: no path-connectedness is needed for any factor.
noncomputable example (x : X) (y : Y) :
    FundamentalGroup (X × Y × X) (x, y, x) ≃*
      FundamentalGroup X x × FundamentalGroup Y y × FundamentalGroup X x :=
  (prodMulEquiv x (y, x)).trans (MulEquiv.prodCongr (MulEquiv.refl _) (prodMulEquiv y x))

end MathlibExtTest.AlgebraicTopology.FundamentalGroupoid.FundamentalGroupProd

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.Etale.PointwiseFiber

/-!
# Tests for étaleness at a prime through the fibres
-/

@[expose] public section

namespace MathlibExtTest.RingTheory.Etale.PointwiseFiber

/-- Étaleness of the fibre map at a prime of the fibre gives étaleness upstairs. -/
example {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [Algebra A B] [IsScalarTower R A B] [Module.Flat A B] [Algebra.FinitePresentation A B]
    (r : Ideal R) [r.IsPrime] (Q : Ideal (r.Fiber B)) [Q.IsPrime]
    (h : letI : Algebra (r.Fiber A) (r.Fiber B) :=
        (Algebra.TensorProduct.map (AlgHom.id R r.ResidueField)
          (IsScalarTower.toAlgHom R A B)).toRingHom.toAlgebra
      Algebra.IsEtaleAt (r.Fiber A) Q) :
    Algebra.IsEtaleAt A
      (Q.comap (Algebra.TensorProduct.includeRight : B →ₐ[R] r.Fiber B).toRingHom) :=
  (Algebra.isEtaleAt_iff_isEtaleAt_fiber r _ Q rfl).mpr h

/-- With `A = R`, an algebra flat and of finite presentation over `R` and étale at `q` has a fibre
map `κ(r) ⊗[R] R → κ(r) ⊗[R] B` étale at every prime of the fibre over `q`. -/
example {R B : Type*} [CommRing R] [CommRing B] [Algebra R B] [Module.Flat R B]
    [Algebra.FinitePresentation R B] (r : Ideal R) [r.IsPrime] (q : Ideal B) [q.IsPrime]
    (Q : Ideal (r.Fiber B)) [Q.IsPrime]
    (hQ : Q.comap (Algebra.TensorProduct.includeRight : B →ₐ[R] r.Fiber B).toRingHom = q)
    [Algebra.IsEtaleAt R q] :
    letI : Algebra (r.Fiber R) (r.Fiber B) :=
      (Algebra.TensorProduct.map (AlgHom.id R r.ResidueField)
        (IsScalarTower.toAlgHom R R B)).toRingHom.toAlgebra
    Algebra.IsEtaleAt (r.Fiber R) Q :=
  (Algebra.isEtaleAt_iff_isEtaleAt_fiber r q Q hQ).mp inferInstance

end MathlibExtTest.RingTheory.Etale.PointwiseFiber

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.HopfAlgebra.PrimitiveTruncation
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Algebra

noncomputable section

open Polynomial AdjoinRoot.PrimitiveTruncation
open scoped TensorProduct

namespace PrimitiveTruncationTest

local notation "F" => ZMod 3
local notation:max "T" n:arg => AdjoinRoot ((X : F[X]) ^ n)
local notation:max "x" n:arg => AdjoinRoot.root ((X : F[X]) ^ n)
local notation "B" => T (3 ^ 2)
local notation "z" => x (3 ^ 2)
attribute [local instance] primePowerHopf

local instance (r : ℕ) : Coalgebra F (T (3 ^ r)) := (primePowerHopf F 3 r).toCoalgebra

-- Testing only the linear mixed coefficient misses the obstruction in characteristic three.
-- At height six the middle coefficient, not six itself, rules out the Hopf structure.
example : coord F 6 1 5 (primitiveTensor F 6 ^ 6) = 0 ∧
    coord F 6 3 3 (primitiveTensor F 6 ^ 6) = 2 ∧
    ¬ ∃ H : HopfAlgebra F (T 6), H.toAlgebra = AdjoinRoot.instAlgebra _ ∧
      (letI := H; InGeneratorDegree F (x 6)) := by
  constructor
  · rw [mixedCoefficient]; decide
  constructor
  · rw [mixedCoefficient]; decide
  · rw [exists_hopf_iff F 6 3 (by decide)]
    rintro ⟨r, h⟩
    rcases r with _ | _ | r
    · norm_num at h
    · norm_num at h
    · have : 9 ≤ 3 ^ (r + 2) := by
        exact Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.le_add_left 2 r)
      omega

-- A nonhomogeneous primitive gives a genuinely nonlinear bialgebra endomorphism.
-- Its cube still has its original value because the ninth power of z vanishes.
example : ∃ f : B →ₐc[F] B, f z = z + z ^ 3 ∧ f (z ^ 3) = z ^ 3 ∧ f ≠ BialgHom.id F B := by
  have hn : z ^ 9 = 0 := root_pow_height F _
  have ht : Bialgebra.IsPrimitiveElem F (z ^ 3) :=
    (pow_isPrimitive_iff F 3 2 (by decide : 3 < 3 ^ 2)).mpr ⟨1, rfl⟩
  have hnz : z ^ 3 ≠ 0 := by
    intro eq
    have e := repr_pow F (3 ^ 2) 3 (3 : Fin (3 ^ 2))
    rw [eq, map_zero] at e
    simp at e
  have : Nontrivial B := ⟨_, _, hnz⟩
  have : CharP B 3 := charP_of_injective_algebraMap (algebraMap F B).injective 3
  have hc : (z + z ^ 3) ^ 3 = z ^ 3 := by
    rw [add_pow_char _ _ 3, ← pow_mul, show 3 * 3 = 9 by decide, hn, add_zero]
  let y : {u : B // Bialgebra.IsPrimitiveElem F u ∧ u ^ (3 ^ 2) = 0} :=
    ⟨z + z ^ 3, (root_isPrimitive F 3 2).add ht, by
      change (z + z ^ 3) ^ (3 * 3) = 0
      rw [pow_mul, hc, ← pow_mul, hn]⟩
  let f := (mapsEquiv F 3 2 B).symm y
  have h : f z = z + z ^ 3 := mapsEquiv_symm_root F 3 2 y
  refine ⟨f, h, by rw [map_pow, h, hc], ?_⟩
  intro hid
  rw [hid, BialgHom.id_apply] at h
  exact hnz (add_left_cancel (h.symm.trans (add_zero z).symm))

-- Adding a lower primitive never cancels a forbidden quartic coefficient.
example : ¬ Bialgebra.IsPrimitiveElem F (z ^ 4 + z ^ 3) := by
  intro hv
  have e := (primitive_iff_support F 3 2 _).mp hv (4 : Fin (3 ^ 2)) (by
    rw [map_add, Finsupp.add_apply, repr_pow, repr_pow]; decide)
  rcases e with ⟨s, hs⟩
  change 4 = 3 ^ s at hs
  have h3 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hdiv : 3 ∣ 4 := hs ▸ dvd_pow_self _ h3
  exact (by decide : ¬ 3 ∣ 4) hdiv

-- The primitive cube gives an actual map from height three to height nine. In the
-- target, the degree-one generator itself cannot be the image: its cube survives.
example : (∃ f : T (3 ^ 1) →ₐc[F] B, f (x (3 ^ 1)) = z ^ 3) ∧
    ¬ ∃ f : T (3 ^ 1) →ₐc[F] B, f (x (3 ^ 1)) = z := by
  have hc : Bialgebra.IsPrimitiveElem F (z ^ 3) :=
    (pow_isPrimitive_iff F 3 2 (by decide : 3 < 3 ^ 2)).mpr ⟨1, rfl⟩
  let y : {u : B // Bialgebra.IsPrimitiveElem F u ∧ u ^ (3 ^ 1) = 0} :=
    ⟨z ^ 3, hc, by rw [← pow_mul]; exact root_pow_height F _⟩
  refine ⟨⟨(mapsEquiv F 3 1 B).symm y, mapsEquiv_symm_root F 3 1 y⟩, ?_⟩
  rintro ⟨f, hf⟩
  have he := (mapsEquiv F 3 1 B f).property.2
  rw [mapsEquiv_apply, hf] at he
  have c := repr_pow F (3 ^ 2) (3 ^ 1) (3 : Fin (3 ^ 2))
  rw [he, map_zero] at c
  simp at c

-- The structure maps have the named values on the quotient itself, and the degree-(2,3)
-- coefficient of the fifth power of its coproduct is 10 = 1 in characteristic three.
example : Bialgebra.counitAlgHom F B z = 0 ∧ HopfAlgebra.antipode F z = -z ∧
    coord F (3 ^ 2) 2 3 (Bialgebra.comulAlgHom F B (z ^ 5)) = 1 := by
  refine ⟨counit_root F 3 2, antipode_root F 3 2, ?_⟩
  rw [map_pow, comul_root, mixedCoefficient]; decide

-- Height one is a legitimate prime-power height: the quotient is nonzero but the root is zero.
example : Bialgebra.IsPrimitiveElem F (x (3 ^ 0)) ∧ x (3 ^ 0) = 0 :=
  ⟨root_isPrimitive F 3 0, by simpa using root_pow_height F 1⟩

-- In characteristic zero even the square-zero truncation fails. No nilpotent is being
-- declared non-primitive here just because an ungraded diagonal was left unspecified.
example : ¬ ∃ H : HopfAlgebra ℚ (AdjoinRoot ((X : ℚ[X]) ^ 2)),
    H.toAlgebra = AdjoinRoot.instAlgebra _ ∧
      (letI := H; InGeneratorDegree ℚ (AdjoinRoot.root ((X : ℚ[X]) ^ 2))) :=
  no_hopf_charZero ℚ 2 (by decide)

end PrimitiveTruncationTest

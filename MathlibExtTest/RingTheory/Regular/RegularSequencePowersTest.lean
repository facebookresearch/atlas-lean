/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Regular.Flat
import MathlibExt.RingTheory.MvPolynomial.RegularSequence
import MathlibExt.RingTheory.Regular.RegularSequencePowers

/-! Tests for powers of regular sequences using two polynomial coordinates at the origin. -/

-- The monoid-homomorphism lemma is unambiguous with both sequence namespaces open.
open RingTheory.Sequence.IsWeaklyRegular RingTheory.Sequence.IsRegular in
#check @map_pow

namespace RegularSequencePowersTest

open MvPolynomial RingTheory.Sequence

private noncomputable abbrev origin (k : Type*) [Field k] : Ideal (MvPolynomial (Fin 2) k) :=
  RingHom.ker (constantCoeff : MvPolynomial (Fin 2) k →+* k)

private instance (k : Type*) [Field k] : (origin k).IsPrime :=
  RingHom.ker_isPrime _

private abbrev LocalRingAtOrigin (k : Type*) [Field k] :=
  Localization.AtPrime (origin k)

private noncomputable abbrev coord (k : Type*) [Field k] (i : Fin 2) : LocalRingAtOrigin k :=
  algebraMap (MvPolynomial (Fin 2) k) (LocalRingAtOrigin k) (X i)

private theorem coord_mem_maximalIdeal (k : Type*) [Field k] (i : Fin 2) :
    coord k i ∈ IsLocalRing.maximalIdeal (LocalRingAtOrigin k) :=
  (IsLocalization.AtPrime.to_map_mem_maximal_iff (LocalRingAtOrigin k) (origin k) (X i)).2
    (constantCoeff_X k i)

private theorem isWeaklyRegular_coords (k : Type*) [Field k] :
    IsWeaklyRegular (LocalRingAtOrigin k) [coord k 0, coord k 1] := by
  let := IsLocalization.flat (LocalRingAtOrigin k) (origin k).primeCompl
  have h := (MvPolynomial.isWeaklyRegular_X_of_injective k id Function.injective_id).of_flat
    (S := LocalRingAtOrigin k) (R := MvPolynomial (Fin 2) k)
  simpa only [List.ofFn_succ, List.ofFn_zero, List.map_cons, List.map_nil, id_eq,
    Fin.succ_zero_eq_one] using h

private theorem coords_mem_maximalIdeal (k : Type*) [Field k] :
    ∀ r ∈ [coord k 0, coord k 1], r ∈ IsLocalRing.maximalIdeal (LocalRingAtOrigin k) := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> exact coord_mem_maximalIdeal k _

private theorem isRegular_coords (k : Type*) [Field k] :
    IsRegular (LocalRingAtOrigin k) [coord k 0, coord k 1] :=
  IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal _
    (coords_mem_maximalIdeal k) (isWeaklyRegular_coords k)

/-- Squaring two coordinates preserves weak regularity in the local ring at the origin. -/
private theorem isWeaklyRegular_coord_sq (k : Type*) [Field k] :
    IsWeaklyRegular (LocalRingAtOrigin k) [coord k 0 ^ 2, coord k 1 ^ 2] :=
  (isWeaklyRegular_coords k).map_pow (by decide) (coords_mem_maximalIdeal k)

/-- A square of the first coordinate is weakly regular on a free module of rank two. -/
private theorem isWeaklyRegular_coord_sq_on_prod (k : Type*) [Field k] :
    IsWeaklyRegular (LocalRingAtOrigin k × LocalRingAtOrigin k) [coord k 0 ^ 2] := by
  have hcoord := ((isWeaklyRegular_cons_iff _ _ _).mp (isWeaklyRegular_coords k)).1
  have hprod : IsWeaklyRegular (LocalRingAtOrigin k × LocalRingAtOrigin k) [coord k 0] := by
    rw [isWeaklyRegular_singleton_iff]
    intro a b hab
    exact Prod.ext (hcoord (congrArg Prod.fst hab)) (hcoord (congrArg Prod.snd hab))
  exact hprod.map_pow (by decide) fun r hr =>
    List.mem_singleton.mp hr ▸ coord_mem_maximalIdeal k 0

/-- Cubing two coordinates preserves regularity in the local ring at the origin. -/
private theorem isRegular_coord_cube (k : Type*) [Field k] :
    IsRegular (LocalRingAtOrigin k) [coord k 0 ^ 3, coord k 1 ^ 3] :=
  (isRegular_coords k).map_pow (by decide)

/-- The first coordinate is a regular singleton, but raising it to the zeroth power fails. -/
private theorem isRegular_coord_and_not_isRegular_coord_pow_zero (k : Type*) [Field k] :
    IsRegular (LocalRingAtOrigin k) [coord k 0] ∧
      ¬ IsRegular (LocalRingAtOrigin k) [coord k 0 ^ 0] := by
  refine ⟨IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal _ ?_ ?_, ?_⟩
  · intro r hr
    rw [List.mem_singleton.mp hr]
    exact coord_mem_maximalIdeal k 0
  · rw [isWeaklyRegular_singleton_iff]
    exact ((isWeaklyRegular_cons_iff _ _ _).mp (isWeaklyRegular_coords k)).1
  · intro h
    apply h.2
    rw [pow_zero, Ideal.ofList_singleton, Ideal.span_singleton_one, Submodule.top_smul]

end RegularSequencePowersTest

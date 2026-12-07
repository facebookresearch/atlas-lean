/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Data.ZMod.Basic
public import MathlibExt.RingTheory.Ideal.Quotient.ReducedAlgebra

/-!
# Nilradical reduction of products of commutative algebras

The comparison is induced by reducing every projection. A residue class is in its kernel
when its representatives are nilpotent in each coordinate; the residue class itself is zero
only if the coordinates have a common nilpotence exponent. In the product of the rings
`ℤ/(2^(n+1))`, the class of the constant sequence `2` is a nonzero kernel element.
-/

@[expose] public section

open CategoryTheory

namespace CommAlgCat

universe u v w

variable {R : Type u} [CommRing R] {ι : Type v} (A : ι → CommAlgCat.{w} R)

local notation "Red[" B "]" => (Functor.obj (reductionFunctor R) B : CommAlgCat R)

/-- The canonical map `(∏ i, A i)_red → ∏ i, (A i)_red` is the algebra map whose `i`th
component is the quotient map induced by the `i`th algebra projection. -/
def reductionPiMap : ((∀ i, A i) ⧸ nilradical (∀ i, A i)) →ₐ[R] (∀ i, Red[A i]) :=
  AlgHom.pi fun i ↦ Ideal.quotientMapₐ (nilradical (A i))
    (Pi.evalAlgHom R (fun j ↦ A j) i) fun _ hx ↦
      mem_nilradical.mpr ((mem_nilradical.mp hx).map (Pi.evalAlgHom R (fun j ↦ A j) i))

/-- At coordinate `i`, the comparison sends the class of `a` to the class of `a i`. -/
@[simp] theorem reductionPiMap_mk (a : ∀ i, A i) (i : ι) :
    reductionPiMap A (Ideal.Quotient.mk (nilradical (∀ j, A j)) a) i =
      Ideal.Quotient.mk (nilradical (A i)) (a i) := rfl

/-- When the index and factor carriers lie in the same universe, postcomposing the comparison
with the `i`th projection gives the image of the original projection under `reductionFunctor`. -/
theorem evalAlgHom_comp_reductionPiMap {κ : Type w} (B : κ → CommAlgCat.{w} R) (i : κ) :
    (Pi.evalAlgHom R (fun j ↦ Red[B j]) i).comp (reductionPiMap B) =
      ((reductionFunctor R).map (ofHom (Pi.evalAlgHom R (fun j ↦ B j) i))).hom := rfl

/-- A representative `a` maps to a kernel element of the reduction comparison exactly when
for each coordinate `i` there is an exponent (allowed to depend on `i`) killing `a i`. -/
theorem mk_mem_ker_reductionPiMap_iff (a : ∀ i, A i) :
    Ideal.Quotient.mk (nilradical (∀ j, A j)) a ∈ RingHom.ker (reductionPiMap A).toRingHom ↔
      ∀ i, ∃ n : ℕ, (a i) ^ n = 0 := by
  rw [RingHom.mem_ker]
  change reductionPiMap A (Ideal.Quotient.mk (nilradical (∀ j, A j)) a) = 0 ↔ _
  constructor
  · intro h i
    have hi := congrFun h i
    rw [reductionPiMap_mk] at hi
    exact mem_nilradical.mp (Ideal.Quotient.eq_zero_iff_mem.mp hi)
  · intro h
    funext i
    rw [reductionPiMap_mk]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_nilradical.mpr (h i))

/-- The class of `a` in the reduction of the product is zero exactly when one exponent
kills every coordinate of `a`. -/
theorem reductionPi_mk_eq_zero_iff (a : ∀ i, A i) :
    Ideal.Quotient.mk (nilradical (∀ i, A i)) a = 0 ↔
      ∃ n : ℕ, ∀ i, (a i) ^ n = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_nilradical]
  exact ⟨fun ⟨n, h⟩ ↦ ⟨n, congrFun h⟩, fun ⟨n, h⟩ ↦ ⟨n, funext h⟩⟩

/-- The product reduction comparison is injective exactly when every coordinatewise
nilpotent tuple admits a common nilpotence exponent. -/
theorem reductionPiMap_injective_iff : Function.Injective (reductionPiMap A) ↔
    ∀ a : ∀ i, A i, (∀ i, ∃ n : ℕ, (a i) ^ n = 0) → ∃ n : ℕ, ∀ i, (a i) ^ n = 0 := by
  change Function.Injective (reductionPiMap A).toRingHom ↔ _
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  constructor
  · intro h a ha
    apply (reductionPi_mk_eq_zero_iff A a).mp
    exact h _ (RingHom.mem_ker.mp ((mk_mem_ker_reductionPiMap_iff A a).mpr ha))
  · intro h x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (reductionPi_mk_eq_zero_iff A a).mpr
      (h a ((mk_mem_ker_reductionPiMap_iff A a).mp (RingHom.mem_ker.mpr hx)))

end CommAlgCat

namespace CommAlgCat

private abbrev zmodFactors (n : ℕ) := of ℤ (ZMod (2 ^ (n + 1)))
private abbrev twos : (n : ℕ) → zmodFactors n := fun _ ↦ 2

/-- The class of the constant sequence `2` in the reduction of `∏ n, ℤ/(2^(n+1))`
is nonzero, but belongs to the kernel of the comparison to the product of the reductions. -/
theorem reductionPiMap_zmod_two_pow_witness :
    let q := Ideal.Quotient.mk (nilradical ((n : ℕ) → ZMod (2 ^ (n + 1))))
      (fun _ ↦ 2)
    q ≠ 0 ∧ reductionPiMap (fun n : ℕ ↦ of ℤ (ZMod (2 ^ (n + 1)))) q = 0 := by
  have cast_pow_zero_iff (i n : ℕ) :
      (2 : ZMod (2 ^ (i + 1))) ^ n = 0 ↔ 2 ^ (i + 1) ∣ 2 ^ n := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      ZMod.natCast_eq_zero_iff (2 ^ n) (2 ^ (i + 1))
  constructor
  · intro h
    obtain ⟨n, hn⟩ := (reductionPi_mk_eq_zero_iff zmodFactors twos).mp h
    have hdiv := (cast_pow_zero_iff n n).mp (hn n)
    exact (not_le_of_gt (pow_lt_pow_right₀ (by decide : (1 : ℕ) < 2) (Nat.lt_succ_self n)))
      (Nat.le_of_dvd (Nat.pow_pos (by decide)) hdiv)
  · apply (RingHom.mem_ker (f := (reductionPiMap zmodFactors).toRingHom)).mp
    apply (mk_mem_ker_reductionPiMap_iff zmodFactors twos).mpr
    exact fun i ↦ ⟨i + 1, (cast_pow_zero_iff i (i + 1)).mpr dvd_rfl⟩

/-- The canonical comparison from the reduction of `∏ n : ℕ, ℤ/(2^(n+1))` to the
product of the reductions of its factors is not injective. -/
theorem reductionPiMap_zmod_two_pow_not_injective :
    ¬ Function.Injective (reductionPiMap (fun n : ℕ ↦ of ℤ (ZMod (2 ^ (n + 1))))) := by
  intro h
  exact reductionPiMap_zmod_two_pow_witness.1
    (h (reductionPiMap_zmod_two_pow_witness.2.trans (map_zero _).symm))

end CommAlgCat

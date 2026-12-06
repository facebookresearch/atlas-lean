/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Frobenius and lifting through square-zero ideals

In prime characteristic `p`, Frobenius annihilates every square-zero ideal `I`. It therefore
factors as a ring map `A ⧸ I →+* A`, with value `a ^ p` on the class of `a`. Its kernel consists
of exactly the classes with a representative whose `p`-th power is zero. Reducing the map
modulo `I` gives the ordinary quotient Frobenius, which can have a strictly larger kernel.
-/

@[expose] public section

namespace Ideal.Quotient

universe u v

variable {A : Type u} [CommRing A] (p : ℕ) [Fact p.Prime] [CharP A p] {I : Ideal A}

/-- Frobenius factors through any square-zero ideal in prime characteristic. The codomain is
`A`, not its quotient: the value is the actual `p`-th power of any representative. -/
def frobeniusOfSqZero (hI : I ^ 2 = ⊥) : A ⧸ I →+* A :=
  lift I (frobenius A p) fun _ ha ↦
    Ideal.pow_eq_zero_of_mem (by simpa only [Ideal.zero_eq_bot] using hI)
      (Fact.out : p.Prime).two_le ha

/-- The descended Frobenius reads the `p`-th power of the given representative upstairs. -/
@[simp] theorem frobeniusOfSqZero_mk (hI : I ^ 2 = ⊥) (a : A) :
    frobeniusOfSqZero p hI (mk I a) = a ^ p := rfl

/-- Precomposing the descended map with the quotient projection is Frobenius on `A`. -/
theorem frobeniusOfSqZero_comp_mk (hI : I ^ 2 = ⊥) :
    (frobeniusOfSqZero p hI).comp (mk I) = frobenius A p :=
  RingHom.ext (frobeniusOfSqZero_mk p hI)

/-- A quotient by a square-zero ideal still has characteristic `p`: the descended Frobenius
reflects the vanishing of the natural-number casts. -/
theorem charP_of_sq_zero (hI : I ^ 2 = ⊥) : CharP (A ⧸ I) p := by
  refine ⟨fun n ↦ ?_⟩
  rw [← CharP.cast_eq_zero_iff A p n]
  constructor
  · intro hn
    simpa only [map_natCast, map_zero] using congrArg (frobeniusOfSqZero p hI) hn
  · intro hn
    simpa only [map_natCast, map_zero] using congrArg (mk I) hn

/-- Postcomposing the descended map with the quotient projection gives the native Frobenius on
`A ⧸ I`, with its inherited characteristic. -/
theorem mk_comp_frobeniusOfSqZero (hI : I ^ 2 = ⊥) :
    letI := charP_of_sq_zero p hI
    (mk I).comp (frobeniusOfSqZero p hI) = frobenius (A ⧸ I) p := by
  let := charP_of_sq_zero p hI
  apply ringHom_ext
  apply RingHom.ext
  intro a
  exact map_pow (mk I) a p

/-- A class belongs to the kernel of the descended Frobenius iff it has a representative with
zero `p`-th power in `A`. This criterion tests vanishing upstairs, not merely in `A ⧸ I`. -/
theorem mem_ker_frobeniusOfSqZero_iff (hI : I ^ 2 = ⊥) (q : A ⧸ I) :
    q ∈ RingHom.ker (frobeniusOfSqZero p hI) ↔ ∃ a : A, mk I a = q ∧ a ^ p = 0 := by
  rw [RingHom.mem_ker]
  constructor
  · intro hq
    obtain ⟨a, rfl⟩ := mk_surjective q
    exact ⟨a, rfl, (frobeniusOfSqZero_mk p hI a).symm.trans hq⟩
  · rintro ⟨a, rfl, ha⟩
    exact (frobeniusOfSqZero_mk p hI a).trans ha

/-- A ring map in characteristic `p` that carries `I` into `J` intertwines the descended
Frobenius maps, using the native induced quotient map. -/
theorem frobeniusOfSqZero_natural {B : Type v} [CommRing B] [CharP B p] {J : Ideal B}
    (hI : I ^ 2 = ⊥) (hJ : J ^ 2 = ⊥) (f : A →+* B) (hf : I ≤ J.comap f) :
    f.comp (frobeniusOfSqZero p hI) =
      (frobeniusOfSqZero p hJ).comp (Ideal.quotientMap J f hf) := by
  apply ringHom_ext
  apply RingHom.ext
  intro a
  simp only [RingHom.comp_apply, frobeniusOfSqZero_mk, Ideal.quotientMap_mk, map_pow]

end Ideal.Quotient

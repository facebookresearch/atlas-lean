/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.Ideal.Pure
public import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Ideal.Maximal
import MathlibExt.RingTheory.Ideal.PureElementwise

/-!
# Pure ideals and closed subsets closed under generalization

* `PrimeSpectrum.bijOn_zeroLocus_pure`: for a commutative ring `R`, `I ↦ V(I)` is a bijection
  from the pure ideals of `R` onto the closed subsets of `Spec R` closed under generalization.

Injectivity is Mathlib's `Ideal.zeroLocus_inj_of_pure`. For surjectivity, a closed subset `Z`
closed under generalization, with vanishing ideal `J`, is the vanishing locus of the pure ideal
`{x | ∃ y ∈ J, x = x * y}`.

Reference: the Stacks project, Algebra, Lemma 10.108.4 (Tag 04PU).
-/

@[expose] public section

open PrimeSpectrum

namespace PrimeSpectrum

variable {R : Type*} [CommRing R]

-- The vanishing locus of a pure ideal is closed under generalization: if `x = x * y` with
-- `y ∈ I` and `I ⊆ 𝔭`, then `x * (1 - y) = 0` with `1 - y ∉ 𝔭`.
private theorem stableUnderGeneralization_zeroLocus_of_pure (I : Ideal R) (hI : I.Pure) :
    StableUnderGeneralization (zeroLocus (I : Set R)) := by
  intro p q hqp hp x hx
  rw [mem_zeroLocus] at hp
  obtain ⟨y, hy, hxy⟩ := (I.pure_iff_forall_exists_eq_mul.1 hI) x hx
  have h0 : x * (1 - y) ∈ q.asIdeal := by
    rw [mul_sub, mul_one, ← hxy, sub_self]
    exact q.asIdeal.zero_mem
  have hy' : 1 - y ∉ q.asIdeal := fun h => p.isPrime.ne_top <|
    (Ideal.eq_top_iff_one _).2 (by
      have := Ideal.add_mem _ (((le_iff_specializes q p).2 hqp) h) (hp hy)
      rwa [sub_add_cancel] at this)
  exact (q.isPrime.mem_or_mem h0).resolve_right hy'

-- For a closed subset `Z = V(J)` closed under generalization, with `J` its vanishing ideal, the
-- ideal `I = {x | ∃ y ∈ J, x = x * y}`.
private def pureIdealOf (J : Ideal R) : Ideal R where
  carrier := {x | ∃ y ∈ J, x = x * y}
  add_mem' := by
    rintro a b ⟨f, hf, ha⟩ ⟨g, hg, hb⟩
    refine ⟨f + g - f * g, J.sub_mem (J.add_mem hf hg) (J.mul_mem_left f hg), ?_⟩
    linear_combination (1 - g) * ha + (1 - f) * hb
  zero_mem' := ⟨0, J.zero_mem, by ring⟩
  smul_mem' := by
    rintro c x ⟨y, hy, hx⟩
    exact ⟨y, hy, by rw [smul_eq_mul, mul_assoc, ← hx]⟩

private theorem pureIdealOf_le (J : Ideal R) : pureIdealOf J ≤ J := by
  rintro x ⟨y, hy, hx⟩
  rw [hx]
  exact J.mul_mem_left x hy

private theorem zeroLocus_pureIdealOf (Z : Set (PrimeSpectrum R)) (hZ : IsClosed Z)
    (hg : StableUnderGeneralization Z) :
    zeroLocus (pureIdealOf (vanishingIdeal Z) : Set R) = Z := by
  set J := vanishingIdeal Z
  have hZJ : zeroLocus (J : Set R) = Z := by
    rw [zeroLocus_vanishingIdeal_eq_closure, hZ.closure_eq]
  refine le_antisymm (fun p hp => ?_) (hZJ ▸ zeroLocus_anti_mono (pureIdealOf_le J))
  rw [mem_zeroLocus] at hp
  let M : Submonoid R :=
    { carrier := {x | ∃ j ∈ J, x = 1 + j}
      mul_mem' := by
        rintro a b ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩
        exact ⟨i + j + i * j, J.add_mem (J.add_mem hi hj) (J.mul_mem_left i hj), by ring⟩
      one_mem' := ⟨0, J.zero_mem, by ring⟩ }
  let S : Submonoid R := p.asIdeal.primeCompl ⊔ M
  have hS0 : Disjoint ((⊥ : Ideal R) : Set R) (S : Set R) := by
    rw [Set.disjoint_left]
    intro z hz hzS
    have hz0 : z = 0 := hz
    obtain ⟨s, hs, m, ⟨j, hj, rfl⟩, hsm⟩ := Submonoid.mem_sup.1 hzS
    rw [hz0] at hsm
    exact hs (hp ⟨-j, J.neg_mem hj, by linear_combination hsm⟩)
  obtain ⟨q, hq, -, hqS⟩ := Ideal.exists_le_prime_disjoint ⊥ S hS0
  have hqp : q ≤ p.asIdeal := by
    intro x hx
    by_contra hxp
    exact Set.disjoint_left.1 hqS hx (Submonoid.mem_sup_left (S := p.asIdeal.primeCompl) hxp)
  have hqJ : q ⊔ J ≠ ⊤ := by
    intro htop
    obtain ⟨a, ha, j, hj, haj⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 htop)
    exact Set.disjoint_left.1 hqS ha (Submonoid.mem_sup_right (S := p.asIdeal.primeCompl)
      ⟨-j, J.neg_mem hj, by linear_combination haj⟩)
  obtain ⟨m, hm, hqm⟩ := Ideal.exists_le_maximal _ hqJ
  have hmZ : (⟨m, hm.isPrime⟩ : PrimeSpectrum R) ∈ Z := by
    rw [← hZJ, mem_zeroLocus]
    exact fun j hj => hqm (Ideal.mem_sup_right hj)
  have hqZ : (⟨q, hq⟩ : PrimeSpectrum R) ∈ Z :=
    hg ((le_iff_specializes ⟨q, hq⟩ ⟨m, hm.isPrime⟩).1 (le_sup_left.trans hqm)) hmZ
  exact hZ.stableUnderSpecialization ((le_iff_specializes ⟨q, hq⟩ p).1 hqp) hqZ

private theorem pure_pureIdealOf (Z : Set (PrimeSpectrum R)) (hZ : IsClosed Z)
    (hg : StableUnderGeneralization Z) : (pureIdealOf (vanishingIdeal Z)).Pure := by
  set J := vanishingIdeal Z
  have hrad : J = (pureIdealOf J).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical, zeroLocus_pureIdealOf Z hZ hg]
  rw [Ideal.pure_iff_forall_exists_eq_mul]
  rintro x ⟨y, hy, hx⟩
  have hyr : y ∈ (pureIdealOf J).radical := hrad ▸ hy
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.1 hyr
  refine ⟨y ^ n, hn, ?_⟩
  have key : ∀ k : ℕ, x = x * y ^ k := by
    intro k
    induction k with
    | zero => rw [pow_zero, mul_one]
    | succ k ih => rw [pow_succ, ← mul_assoc, ← ih, ← hx]
  exact key n

/-- **Pure ideals and closed subsets closed under generalization.** For a commutative ring `R`,
`I ↦ V(I)` is a bijection from the pure ideals of `R` onto the closed subsets of `Spec R` that are
closed under generalization. -/
theorem bijOn_zeroLocus_pure :
    Set.BijOn (fun I : Ideal R => zeroLocus (I : Set R)) {I | I.Pure}
      {Z | IsClosed Z ∧ StableUnderGeneralization Z} := by
  refine ⟨fun I hI => ⟨isClosed_zeroLocus _, stableUnderGeneralization_zeroLocus_of_pure I hI⟩,
    fun I hI J hJ h => (@Ideal.zeroLocus_inj_of_pure _ _ I J hI hJ).1 h, ?_⟩
  rintro Z ⟨hZ, hg⟩
  exact ⟨pureIdealOf (vanishingIdeal Z), pure_pureIdealOf Z hZ hg, zeroLocus_pureIdealOf Z hZ hg⟩

end PrimeSpectrum

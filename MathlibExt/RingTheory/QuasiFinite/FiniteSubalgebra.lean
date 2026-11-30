/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.ZariskisMainTheorem

/-!
# A finite subalgebra adapted to finitely many quasi-finite primes

Let `S` be a finitely generated `R`-algebra and `q₁, …, qₙ` primes of `S` at which `S` is
quasi-finite over `R`. Zariski's main theorem in Mathlib
(`Algebra.QuasiFiniteAt.exists_fg_and_exists_notMem_and_awayMap_bijective`) gives, for each `qᵢ`,
a finite subalgebra `Sᵢ` and `rᵢ ∈ Sᵢ ∖ qᵢ` with `(Sᵢ)_{rᵢ} ≅ S_{rᵢ}`. This module takes one
finite subalgebra `S'` for all the `qᵢ` at once, the supremum of the `Sᵢ`.

It supports the decomposition of a quasi-finite algebra over a henselian local ring into a finite
part and a part with empty closed fibre (Stacks Project, Tag 04GG, item (13); M. Raynaud,
*Hauteurs et isogénies*, Astérisque 127 (1985), Exposé VII, §1.2, p. 202), which is stated in a
module built on this one. The declarations carry `--` comments and no docstrings:

* `Localization.awayMap_injective_of_injective`: localization away from an element preserves
  injectivity;
* `Subalgebra.awayMap_val_bijective_of_le`: if `T ≤ T'` and `T_r → S_r` is bijective, so is
  `T'_r → S_r`;
* `Algebra.exists_finite_subalgebra_forall_awayMap_val_bijective`: the finite subalgebra for
  finitely many primes.
-/

@[expose] public section

namespace Localization

-- Localization away from an element preserves injectivity of a ring homomorphism.
theorem awayMap_injective_of_injective {A B : Type*} [CommRing A] [CommRing B] {f : A →+* B}
    (hf : Function.Injective f) (r : A) : Function.Injective (awayMap f r) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers r) x
  rw [awayMap, IsLocalization.Away.map, IsLocalization.map_mk',
    IsLocalization.mk'_eq_zero_iff] at hx
  obtain ⟨⟨m, hm⟩, hk⟩ := hx
  obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hm
  rw [IsLocalization.mk'_eq_zero_iff]
  refine ⟨⟨r ^ k, k, rfl⟩, hf ?_⟩
  rw [map_mul, map_pow, map_zero]
  exact hk

end Localization

namespace Subalgebra

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

-- If `T ≤ T'` and `T_r → S_r` is bijective for some `r ∈ T`, then so is `T'_r → S_r`.
theorem awayMap_val_bijective_of_le {T T' : Subalgebra R S} (h : T ≤ T') {r : T}
    (hr : Function.Bijective (Localization.awayMap T.val.toRingHom r)) :
    Function.Bijective (Localization.awayMap T'.val.toRingHom (inclusion h r)) := by
  refine ⟨Localization.awayMap_injective_of_injective Subtype.val_injective _, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := hr.2 y
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers r) x
  obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).mp s.2
  refine ⟨IsLocalization.mk' (Localization.Away (inclusion h r)) (inclusion h a)
    (⟨inclusion h r ^ n, n, rfl⟩ : Submonoid.powers (inclusion h r)), ?_⟩
  simp only [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_mk']
  exact IsLocalization.mk'_eq_iff_eq.mpr (by simp [← hn, mul_comm])

end Subalgebra

namespace Algebra

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

-- Zariski's main theorem at finitely many points: if `S` is finitely generated and quasi-finite
-- over `R` at each prime of `s`, there is one finite subalgebra `S'` of `S` such that for each
-- `q ∈ s` some `r ∈ S'` outside `q` has `S'_r → S_r` bijective.
theorem exists_finite_subalgebra_forall_awayMap_val_bijective [Algebra.FiniteType R S]
    (s : Finset (PrimeSpectrum S)) (hs : ∀ q ∈ s, Algebra.QuasiFiniteAt R q.asIdeal) :
    ∃ S' : Subalgebra R S, Module.Finite R S' ∧ ∀ q ∈ s, ∃ r : S', (r : S) ∉ q.asIdeal ∧
      Function.Bijective (Localization.awayMap S'.val.toRingHom r) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⊥, Subalgebra.finite_bot, by simp⟩
  | insert q s _ ih =>
    obtain ⟨S₁, _, h₁⟩ := ih fun q' hq' => hs q' (Finset.mem_insert_of_mem hq')
    have := hs q (Finset.mem_insert_self q s)
    obtain ⟨S₂, hS₂, r, hr, hb⟩ :=
      Algebra.QuasiFiniteAt.exists_fg_and_exists_notMem_and_awayMap_bijective (R := R) q.asIdeal
    have : Module.Finite R S₂ := Module.Finite.iff_fg.mpr hS₂
    refine ⟨S₁ ⊔ S₂, Subalgebra.finite_sup S₁ S₂, fun q' hq' => ?_⟩
    rcases Finset.mem_insert.mp hq' with rfl | hq'
    · exact ⟨Subalgebra.inclusion le_sup_right r, hr,
        Subalgebra.awayMap_val_bijective_of_le le_sup_right hb⟩
    · obtain ⟨r', hr', hb'⟩ := h₁ q' hq'
      exact ⟨Subalgebra.inclusion le_sup_left r', hr',
        Subalgebra.awayMap_val_bijective_of_le le_sup_left hb'⟩

end Algebra

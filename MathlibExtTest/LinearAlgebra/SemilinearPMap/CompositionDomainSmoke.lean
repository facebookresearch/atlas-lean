/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.SemilinearPMap.NaturalComposition
public import Mathlib.Algebra.Divisibility.Basic
public meta import Lean.Elab.Tactic.Omega

/-!
# Partial composition over the natural-number semiring

Doubling is defined on 2ℕ and tripling on 3ℕ. Their natural composite is defined
on 6ℕ: 2 is admitted by the inner domain but its image 4 misses the outer domain,
and 3 is admitted by the outer domain but misses the inner domain. Restricting
only the doubler to 3ℕ has the same domain while retaining a different value.
The zero vector remains in the natural domain and has its actual zero value.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

namespace MathlibExtTest.LinearAlgebra.CompositionDomainSmoke

private def multiples (d : ℕ) : Submodule ℕ ℕ where
  carrier := {n | d ∣ n}
  zero_mem' := dvd_zero d
  add_mem' := by
    intro a b ha hb
    exact Nat.dvd_add ha hb
  smul_mem' := by
    intro c n hn
    change d ∣ c * n
    exact dvd_mul_of_dvd_right hn c

private def partialScale (d k : ℕ) : SemilinearPMap (RingHom.id ℕ) ℕ ℕ where
  domain := multiples d
  toFun :=
    { toFun := fun n => k * (n : ℕ)
      map_add' := by
        intro x y
        change k * ((x : ℕ) + (y : ℕ)) = k * (x : ℕ) + k * (y : ℕ)
        exact Nat.mul_add k (x : ℕ) (y : ℕ)
      map_smul' := by
        intro c x
        change k * (c * (x : ℕ)) = c * (k * (x : ℕ))
        exact Nat.mul_left_comm k c (x : ℕ) }

private def evenDoubler : SemilinearPMap (RingHom.id ℕ) ℕ ℕ := partialScale 2 2

private def thirdTripler : SemilinearPMap (RingHom.id ℕ) ℕ ℕ := partialScale 3 3

private theorem compositionTriple :
    RingHomCompTriple (RingHom.id ℕ) (RingHom.id ℕ) (RingHom.id ℕ) := ⟨rfl⟩

attribute [local instance] compositionTriple

private def naturalComposite : SemilinearPMap (RingHom.id ℕ) ℕ ℕ :=
  thirdTripler.naturalComp (rho := RingHom.id ℕ) evenDoubler

private def restrictedDoubler : SemilinearPMap (RingHom.id ℕ) ℕ ℕ :=
  evenDoubler.domRestrict (multiples 3)

private theorem naturalDomain (n : ℕ) : n ∈ naturalComposite.domain ↔ 6 ∣ n := by
  have h : n ∈ naturalComposite.domain ↔
      ∃ hn : n ∈ evenDoubler.domain, evenDoubler ⟨n, hn⟩ ∈ thirdTripler.domain :=
    SemilinearPMap.mem_domain_naturalComp (rho := RingHom.id ℕ) thirdTripler evenDoubler n
  rw [h]
  constructor
  · rintro ⟨heven, hthird⟩
    change 2 ∣ n at heven
    change 3 ∣ 2 * n at hthird
    obtain ⟨a, ha⟩ := heven
    obtain ⟨b, hb⟩ := hthird
    exact ⟨n / 6, by omega⟩
  · rintro ⟨k, hk⟩
    have heven : n ∈ evenDoubler.domain := by
      change 2 ∣ n
      exact ⟨3 * k, by omega⟩
    refine ⟨heven, ?_⟩
    change 3 ∣ 2 * n
    exact ⟨4 * k, by omega⟩

private theorem restrictedDomain (n : ℕ) : n ∈ restrictedDoubler.domain ↔ 6 ∣ n := by
  change n ∈ (evenDoubler.domRestrict (multiples 3)).domain ↔ 6 ∣ n
  rw [SemilinearPMap.domRestrict_domain]
  change (3 ∣ n ∧ 2 ∣ n) ↔ 6 ∣ n
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨n / 6, by omega⟩
  · rintro ⟨k, hk⟩
    exact ⟨⟨2 * k, by omega⟩, ⟨3 * k, by omega⟩⟩

private theorem sixEven : 6 ∈ evenDoubler.domain := by
  change 2 ∣ 6
  decide

private theorem sixImageThird : evenDoubler ⟨6, sixEven⟩ ∈ thirdTripler.domain := by
  change 3 ∣ 2 * 6
  decide

private theorem sixComposite : 6 ∈ naturalComposite.domain :=
  (naturalDomain 6).mpr (by decide)

private theorem sixRestricted : 6 ∈ restrictedDoubler.domain :=
  (restrictedDomain 6).mpr (by decide)

private theorem compositeAtSix : naturalComposite ⟨6, sixComposite⟩ = 36 := by
  have h := SemilinearPMap.naturalComp_apply (rho := RingHom.id ℕ) thirdTripler evenDoubler
    6 sixComposite sixEven sixImageThird
  calc
    naturalComposite ⟨6, sixComposite⟩ =
        thirdTripler ⟨evenDoubler ⟨6, sixEven⟩, sixImageThird⟩ := h
    _ = 36 := by
      change 3 * (2 * 6) = 36
      decide

private theorem restrictedAtSix : restrictedDoubler ⟨6, sixRestricted⟩ = 12 := by
  have h := SemilinearPMap.domRestrict_apply evenDoubler (multiples 3)
    ⟨6, sixRestricted⟩ ⟨6, sixEven⟩ rfl
  calc
    restrictedDoubler ⟨6, sixRestricted⟩ = evenDoubler ⟨6, sixEven⟩ := h
    _ = 12 := by
      change 2 * 6 = 12
      decide

-- The two given domains are proper submodules of an actual semiring module.
example : 2 ∈ evenDoubler.domain ∧ 1 ∉ evenDoubler.domain ∧
    3 ∈ thirdTripler.domain ∧ 1 ∉ thirdTripler.domain := by
  change 2 ∣ 2 ∧ ¬2 ∣ 1 ∧ 3 ∣ 3 ∧ ¬3 ∣ 1
  decide

-- The full natural domain is computed, not supplied as a construction premise.
example : naturalComposite.domain = multiples 6 := by
  ext n
  exact naturalDomain n

-- Both domain checks matter: neither original partial domain suffices by itself.
example : 2 ∈ evenDoubler.domain ∧ 2 ∉ naturalComposite.domain ∧
    3 ∈ thirdTripler.domain ∧ 3 ∉ naturalComposite.domain := by
  refine ⟨by change 2 ∣ 2; decide, ?_, by change 3 ∣ 3; decide, ?_⟩
  · rw [naturalDomain]
    decide
  · rw [naturalDomain]
    decide

-- Restriction keeps the value, while composition applies the actual outer map.
example : restrictedDoubler.domain = naturalComposite.domain ∧
    restrictedDoubler ⟨6, sixRestricted⟩ = 12 ∧
    naturalComposite ⟨6, sixComposite⟩ = 36 := by
  refine ⟨?_, restrictedAtSix, compositeAtSix⟩
  ext n
  exact (restrictedDomain n).trans (naturalDomain n).symm

-- A partial semimodule domain includes zero; the actual composite evaluates it to zero.
example : 0 ∈ naturalComposite.domain ∧
    naturalComposite ⟨0, (naturalDomain 0).mpr (dvd_zero 6)⟩ = 0 := by
  have hz : 0 ∈ naturalComposite.domain := (naturalDomain 0).mpr (dvd_zero 6)
  have heven : 0 ∈ evenDoubler.domain := by change 2 ∣ 0; decide
  have hthird : evenDoubler ⟨0, heven⟩ ∈ thirdTripler.domain := by
    change 3 ∣ 2 * 0
    decide
  refine ⟨hz, ?_⟩
  have h := SemilinearPMap.naturalComp_apply (rho := RingHom.id ℕ) thirdTripler evenDoubler
    0 hz heven hthird
  calc
    naturalComposite ⟨0, (naturalDomain 0).mpr (dvd_zero 6)⟩ =
        thirdTripler ⟨evenDoubler ⟨0, heven⟩, hthird⟩ := h
    _ = 0 := by
      change 3 * (2 * 0) = 0
      decide

end MathlibExtTest.LinearAlgebra.CompositionDomainSmoke

end

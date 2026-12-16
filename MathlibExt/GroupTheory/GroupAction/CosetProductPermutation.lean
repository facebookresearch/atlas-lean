/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.GroupTheory.Coset.Card

/-!
# A permutation representation compatible with a subgroup

Let `H` be a subgroup of a finite group `G` with `#G = n * k` and `#H = k`. Choosing coset
representatives identifies `G` with `Fin n × H` so that right multiplication by `h ∈ H` acts on the
second factor; transporting the left regular action of `G` along this identification gives a
faithful action `G →* Equiv.Perm (Fin n × H)` that commutes with right multiplication by `H` on the
second coordinate.

## Main results

* `Subgroup.exists_injective_perm_fin_prod_of_card_eq`: the representation.
-/

@[expose] public section

namespace Subgroup

variable {G : Type*} [Group G] [Fintype G]

/-- If `#G = n * k` and the subgroup `H` has `k` elements, then there is an injective homomorphism
`φ : G →* Equiv.Perm (Fin n × H)` with `φ g (i, x * h) = ((φ g (i, x)).1, (φ g (i, x)).2 * h)` for
all `h ∈ H`. -/
theorem exists_injective_perm_fin_prod_of_card_eq (H : Subgroup G) (n k : ℕ)
    (hG : Fintype.card G = n * k) (hH : Nat.card H = k) :
    ∃ φ : G →* Equiv.Perm (Fin n × H),
      Function.Injective φ ∧
      ∀ (g : G) (x : Fin n × H) (h : H),
        φ g (x.1, x.2 * h) = ((φ g x).1, (φ g x).2 * h) := by
  classical
  let rep : G ⧸ H → G := fun q => q.out
  have hmk (q : G ⧸ H) (h : H) : ((rep q * (h : G) : G) : G ⧸ H) = q := by
    rw [QuotientGroup.mk_mul_of_mem _ h.2, QuotientGroup.out_eq']
  let coord : (G ⧸ H) × H → G := fun z => rep z.1 * (z.2 : G)
  have coord_inj : Function.Injective coord := by
    rintro ⟨q, x⟩ ⟨q', x'⟩ heq
    change rep q * (x : G) = rep q' * (x' : G) at heq
    have hq : q = q' := by
      rw [← hmk q x, ← hmk q' x', heq]
    subst q'
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel heq))
  have coord_surj : Function.Surjective coord := by
    intro y
    let q : G ⧸ H := y
    have hr : (rep q)⁻¹ * y ∈ H :=
      QuotientGroup.eq.mp ((QuotientGroup.out_eq' q).trans rfl)
    exact ⟨(q, ⟨_, hr⟩), mul_inv_cancel_left (rep q) y⟩
  let baseEquiv : (G ⧸ H) × H ≃ G :=
    Equiv.ofBijective coord ⟨coord_inj, coord_surj⟩
  have hcard : Fintype.card (G ⧸ H) * Fintype.card H = Fintype.card G := by
    simpa only [Fintype.card_prod] using Fintype.card_congr baseEquiv
  have hH' : Fintype.card H = k := by
    simpa only [Nat.card_eq_fintype_card] using hH
  have hprod : Fintype.card (G ⧸ H) * k = n * k := by
    simpa only [hH', hG] using hcard
  have hk : 0 < k := by
    rw [← hH']
    exact Fintype.card_pos_iff.mpr ⟨(1 : H)⟩
  have hQ : Fintype.card (G ⧸ H) = n := Nat.eq_of_mul_eq_mul_right hk hprod
  let qEquiv : Fin n ≃ G ⧸ H := Fintype.equivOfCardEq (by simp [hQ])
  let e : Fin n × H ≃ G := (Equiv.prodCongr qEquiv (Equiv.refl H)).trans baseEquiv
  have he_right (i : Fin n) (x h : H) : e (i, x * h) = e (i, x) * (h : G) := by
    change rep (qEquiv i) * ((x : G) * (h : G)) = (rep (qEquiv i) * (x : G)) * (h : G)
    exact (mul_assoc _ _ _).symm
  let φ : G →* Equiv.Perm (Fin n × H) :=
    { toFun := fun g => (e.trans (Equiv.mulLeft g)).trans e.symm
      map_one' := by
        apply Equiv.ext
        intro z
        change e.symm ((1 : G) * e z) = z
        simp
      map_mul' := by
        intro g₁ g₂
        apply Equiv.ext
        intro z
        change e.symm ((g₁ * g₂) * e z) = e.symm (g₁ * e (e.symm (g₂ * e z)))
        rw [Equiv.apply_symm_apply e, mul_assoc] }
  have heφ (g : G) (z : Fin n × H) : e (φ g z) = g * e z := by
    change e (e.symm (g * e z)) = g * e z
    exact Equiv.apply_symm_apply e (g * e z)
  have hφ : Function.Injective φ := by
    intro g₁ g₂ hg
    let z : Fin n × H := e.symm (1 : G)
    have hz : φ g₁ z = φ g₂ z := congrArg (fun p : Equiv.Perm (Fin n × H) => p z) hg
    calc
      g₁ = g₁ * e z := by simp [z]
      _ = e (φ g₁ z) := (heφ g₁ z).symm
      _ = e (φ g₂ z) := congrArg e hz
      _ = g₂ * e z := heφ g₂ z
      _ = g₂ := by simp [z]
  refine ⟨φ, hφ, ?_⟩
  intro g z h
  rcases z with ⟨i, x⟩
  apply Equiv.injective e
  calc
    e (φ g (i, x * h)) = g * e (i, x * h) := heφ g (i, x * h)
    _ = g * (e (i, x) * (h : G)) := by rw [he_right]
    _ = (g * e (i, x)) * (h : G) := (mul_assoc g (e (i, x)) (h : G)).symm
    _ = e (φ g (i, x)) * (h : G) := by rw [heφ]
    _ = e ((φ g (i, x)).1, (φ g (i, x)).2 * h) := by
      simpa using (he_right (φ g (i, x)).1 (φ g (i, x)).2 h).symm

end Subgroup

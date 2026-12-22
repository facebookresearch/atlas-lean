/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finsupp.Basic
import Mathlib.Tactic

/-!
# The rational square classes in sign and prime coordinates

## References

* J. S. Milne, *Fields and Galois Theory*, Example 5.31(b).
-/

namespace Rat
noncomputable section
private abbrev bits := ZMod 2 × (Nat.Primes →₀ ZMod 2)
private def signBit (u : ℚˣ) : ZMod 2 := if (u:ℚ)<0 then 1 else 0
private noncomputable def vp (u : ℚˣ) (p : Nat.Primes) : ZMod 2 := (padicValRat p.val u : ℤ)

private noncomputable def coords : ℚˣ →* Multiplicative bits where
  toFun u := Multiplicative.ofAdd (signBit u,Finsupp.ofSupportFinite (vp u) (by
    refine (((u:ℚ).num.natAbs.primeFactors ∪ (u:ℚ).den.primeFactors).finite_toSet.preimage
      Subtype.val_injective.injOn).subset ?_
    intro p hp; by_contra h; simp only [Set.mem_preimage,Finset.coe_union,Set.mem_union,
      Finset.mem_coe,Nat.mem_primeFactors,not_or] at h
    have n : ¬p.val∣(u:ℚ).num.natAbs := fun d =>
      h.1 ⟨p.prop,d,Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr u.ne_zero)⟩
    have d : ¬p.val∣(u:ℚ).den := fun hd => h.2 ⟨p.prop,hd,(u:ℚ).den_ne_zero⟩
    have nn : ¬(p.val:ℤ)∣(u:ℚ).num := fun h => n (by simpa using Int.natAbs_dvd_natAbs.mpr h)
    apply hp
    simp [vp,padicValRat.multiplicity_sub_multiplicity,multiplicity_eq_zero_of_not_dvd nn,
      multiplicity_eq_zero_of_not_dvd d]))
  map_one' := by
    apply Multiplicative.toAdd.injective; apply Prod.ext
    · change signBit 1=0; simp [signBit]
    · ext p; change vp 1 p=0; simp [vp]
  map_mul' u v := by
    apply Multiplicative.toAdd.injective; apply Prod.ext
    · change signBit (u*v)=signBit u+signBit v; dsimp [signBit]
      rcases lt_or_gt_of_ne u.ne_zero with hu|hu <;> rcases lt_or_gt_of_ne v.ne_zero with hv|hv
      · simp only [hu,hv,(mul_pos_of_neg_of_neg hu hv).not_gt,ite_false,ite_true]; decide
      · simp [hu,hv.not_gt,mul_neg_of_neg_of_pos hu hv]
      · simp [hu.not_gt,hv,mul_neg_of_pos_of_neg hu hv]
      · simp [hu.not_gt,hv.not_gt,(mul_pos hu hv).not_gt]
    · ext p; let : Fact p.val.Prime := ⟨p.prop⟩
      change ((padicValRat p.val ((u:ℚ)*v):ℤ):ZMod 2)=_+_
      rw [padicValRat.mul u.ne_zero v.ne_zero,Int.cast_add]; rfl

private lemma values (u : ℚˣ) : (coords u).toAdd.1=signBit u ∧
    ∀ p : Nat.Primes, (coords u).toAdd.2 p=vp u p := ⟨rfl,fun _ => rfl⟩

private noncomputable def pu (p : Nat.Primes) : ℚˣ :=
  Units.mk0 (p.val:ℚ) (by exact_mod_cast p.prop.ne_zero)

private lemma primebit (p : Nat.Primes) : (coords (pu p)).toAdd=(0,Finsupp.single p 1) := by
  apply Prod.ext
  · change signBit (pu p)=0; simp [signBit,pu,not_lt.mpr (Nat.cast_nonneg _)]
  · ext q; change vp (pu p) q=_; rw [Finsupp.single_apply]; by_cases eq : p=q
    · subst q; simp [vp,pu,padicValRat.self p.prop.one_lt]
    · have nd : ¬q.val∣p.val := fun h =>
        eq (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.prop p.prop).mp h).symm)
      simp [vp,pu,padicValRat.of_nat,multiplicity_eq_zero_of_not_dvd nd,eq]

private lemma signbit : (coords (-1)).toAdd=(1,0) := by
  apply Prod.ext
  · norm_num [values,signBit]
  · ext p; change vp (-1) p=0; simp [vp]

private noncomputable def rep (v : bits) : ℚˣ := (-1)^v.1.val * ∏ p ∈ v.2.support, pu p
private lemma right (v : bits) : (coords (rep v)).toAdd=v := by
  have ps (s : Finset Nat.Primes) :
      (coords (∏ p ∈ s, pu p)).toAdd=(0,∑ p ∈ s,Finsupp.single p 1) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty,map_one,Finset.sum_empty]; rfl
    | @insert x s hx ih =>
      rw [Finset.prod_insert hx,Finset.sum_insert hx,map_mul]
      change (coords (pu x)).toAdd+_=_; rw [primebit,ih]; rfl
  change (coords ((-1)^v.1.val * _)).toAdd=_; rw [map_mul,map_pow]
  change v.1.val • (coords (-1)).toAdd+(coords (∏ p ∈ v.2.support, pu p)).toAdd=_
  rw [signbit,ps]; apply Prod.ext
  · simp
  · ext p; change v.1.val • (0:ZMod 2)+(∑ i ∈ v.2.support,Finsupp.single i (1:ZMod 2)) p=_
    by_cases h : p∈v.2.support
    · have nz := Finsupp.mem_support_iff.mp h
      have one : v.2 p=1 := (by decide : ∀ k : ZMod 2, k≠0 → k=1) _ nz
      simp [Finsupp.single_apply,h,one]
    · simp [Finsupp.single_apply,h,Finsupp.notMem_support_iff.mp h]

/-- **Rational square classes in sign and prime-parity coordinates.** Let $S$ be the subgroup
of squares of $\mathbb{Q}^\times$. There is a group isomorphism $e$ from $\mathbb{Q}^\times/S$
to the product of $\mathbb{Z}/2$ with the finitely supported functions from the primes to
$\mathbb{Z}/2$ (written multiplicatively). It sends the class of $u$ to the sign bit ($1$ if
$u < 0$, $0$ otherwise) together with the function $p \mapsto v_p(u) \bmod 2$ over all primes,
where $v_p$ is the $p$-adic valuation; this function is nonzero at only finitely many primes.
The inverse sends $(s, f)$ to the class of $(-1)^s \prod_{p : f(p) \ne 0} p$.

Source: J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf),
v5.10, Example 5.31(b), p. 76. The coordinate equivalence packages Milne's signed squarefree
representative. -/
public theorem rational_squareclass_sign_prime_parity_equivalence :
    let S := (powMonoidHom 2 : ℚˣ →* ℚˣ).range
    ∃ e : (ℚˣ ⧸ S) ≃* Multiplicative (ZMod 2 × (Nat.Primes →₀ ZMod 2)),
      (∀ u : ℚˣ, (e (QuotientGroup.mk u)).toAdd.1=(if (u:ℚ)<0 then 1 else 0) ∧
        ∀ p : Nat.Primes, (e (QuotientGroup.mk u)).toAdd.2 p=(padicValRat p.val u:ℤ)) ∧
      ∀ b : ZMod 2 × (Nat.Primes →₀ ZMod 2),
        e.symm (Multiplicative.ofAdd b) = QuotientGroup.mk ((-1:ℚˣ)^b.1.val *
          ∏ p ∈ b.2.support, Units.mk0 (p.val:ℚ) (by exact_mod_cast p.prop.ne_zero)) := by
  intro S; have ker : coords.ker=S := by
    ext u; change coords u=1 ↔ ∃ v : ℚˣ, v^2=u
    have eq : coords u=1 ↔ signBit u=0 ∧ ∀ p, vp u p=0 := by
      change Multiplicative.ofAdd _=Multiplicative.ofAdd _ ↔ _
      change (signBit u,Finsupp.ofSupportFinite (vp u) _)=(0,0) ↔ _
      simp only [Prod.mk.injEq,Finsupp.ext_iff,Finsupp.zero_apply]; rfl
    rw [eq]; constructor
    · rintro ⟨sg,h⟩; have sq : IsSquare (u:ℚ) := Rat.isSquare_iff_even_factorization.mpr ⟨by
            simpa [signBit] using sg,fun p hp => by
          have hv := h (⟨p,hp⟩ : Nat.Primes); change ((padicValRat p u:ℤ):ZMod 2)=0 at hv
          exact even_iff_two_dvd.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hv)⟩
      obtain ⟨v,hv⟩ := sq; have nv : v≠0 := by rintro rfl; simp at hv
      exact ⟨Units.mk0 v nv,Units.ext (by simpa [pow_two] using hv.symm)⟩
    · rintro ⟨v,rfl⟩; constructor
      · rcases lt_or_gt_of_ne v.ne_zero with h|h <;> simp [signBit,sq_nonneg]
      · intro p; let : Fact p.val.Prime := ⟨p.prop⟩; simp [vp,show (2:ZMod 2)=0 by decide]
  have sur : Function.Surjective coords := fun v =>
     ⟨rep v.toAdd,Multiplicative.toAdd.injective (right _)⟩
  let e := QuotientGroup.liftEquiv S sur ker.symm
  refine ⟨e,values,?_⟩; intro v; apply e.injective; rw [e.apply_symm_apply]
  change Multiplicative.ofAdd v=coords (rep v); exact Multiplicative.toAdd.injective (right v).symm

end
end Rat

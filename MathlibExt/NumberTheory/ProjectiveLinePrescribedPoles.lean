/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

/-!
# A numerator basis for rational functions with prescribed poles

## References

* J. S. Milne, *Elliptic Curves*, second edition, I, Example 4.6.
-/

open Polynomial Module
namespace RatFunc

/-- **A fixed pole divisor on the projective line gives an explicit numerator basis.**
Over an algebraically closed field $k$, form $D=\prod(T-a_i)^{r_i}$ of degree
$d=\sum r_i$. Finite pole orders are read from the reduced denominator, and absence of a pole
at infinity means nonpositive rational-function degree.
The resulting subspace has basis $T^j/D$ for $0\leq j\leq d$; every element has a unique
numerator of degree at most $d$ with this prescribed denominator. Distinctness of the $a_i$
and positivity of the $r_i$ are the source's hypotheses; the statement holds without them,
since $\operatorname{ord}_x D$ is read from $D$ itself.

Source: J. S. Milne, [*Elliptic Curves*, second edition](https://www.jmilne.org/math/Books/EC2.pdf), I, Example 4.6, p. 31. The basis spells out the numerator description there. -/
public theorem projective_line_prescribed_poles_numerator_basis {k : Type*} [Field k]
    [IsAlgClosed k] {ι : Type*} [Fintype ι] (a : ι → k) (_ha : Function.Injective a)
    (r : ι → ℕ) (_hr : ∀ i, 0 < r i) :
    let D : k[X] := ∏ i, (Polynomial.X-Polynomial.C (a i))^(r i)
    let d := ∑ i, r i; let Q := algebraMap k[X] (RatFunc k) D
    ∃ S : Submodule k (RatFunc k),
      (∀ z, z∈S ↔ z.intDegree≤0 ∧ ∀ x : k, z.denom.rootMultiplicity x≤D.rootMultiplicity x) ∧
      (∀ z, z∈S ↔ ∃! P : degreeLT k (d+1), algebraMap k[X] (RatFunc k) P.val/Q=z) ∧
      ∃ B : Basis (Fin (d+1)) k S, (∀ i, (B i : RatFunc k)=X^i.val/Q) ∧ finrank k S=d+1 := by
  classical
  intro D d Q
  have mon : D.Monic := monic_prod_of_monic _ _ (fun i _ => (monic_X_sub_C (a i)).pow _)
  have nz : Q≠0 := algebraMap_ne_zero mon.ne_zero
  have nd : D.natDegree=d := by
    rw [natDegree_prod _ _ (fun i _ => pow_ne_zero _ (X_sub_C_ne_zero _))]
    simp [d,natDegree_pow]
  let M : degreeLT k (d+1) →ₗ[k] RatFunc k := {
    toFun P := algebraMap k[X] (RatFunc k) P.val/Q
    map_add' := fun u v => by rw [Submodule.coe_add,map_add,add_div]
    map_smul' := fun c v => by
      change algebraMap k[X] (RatFunc k) (c • v.val)/Q=c • (algebraMap _ _ v.val/Q)
      rw [Polynomial.smul_eq_C_mul,map_mul,Algebra.smul_def,RatFunc.algebraMap_C]
      change RatFunc.C c*_ / _ = RatFunc.C c*(_ / _); ring }
  have inj : Function.Injective M := by
    intro u v h; apply Subtype.ext; apply RatFunc.algebraMap_injective k
    exact (div_left_inj₀ nz).mp h
  have eqr (z : RatFunc k) : z∈M.range ↔
      ∃! P : degreeLT k (d+1), algebraMap k[X] (RatFunc k) P.val/Q=z := by
    constructor
    · rintro ⟨P,e⟩; exact ⟨P,e,fun U h => inj (h.trans e.symm)⟩
    · rintro ⟨P,e,_⟩; exact ⟨P,e⟩
  have dv (z : RatFunc k) : z.denom ∣ D ↔
      ∀ x : k, z.denom.rootMultiplicity x≤D.rootMultiplicity x := by
    rw [(IsAlgClosed.splits z.denom).dvd_iff_roots_le_roots z.denom_ne_zero mon.ne_zero,
      Multiset.le_iff_count]; simp [count_roots]
  refine ⟨M.range,?_,eqr,?_⟩
  · intro z; rw [←dv]; constructor
    · rintro ⟨P,rfl⟩; have e : M P=algebraMap _ _ P.val/Q := rfl
      refine ⟨?_,(denom_dvd mon.ne_zero).mpr ⟨P.val,rfl⟩⟩
      rcases eq_or_ne P.val 0 with h|h
      · simp [e,h]
      · rw [e,intDegree_div (algebraMap_ne_zero h) nz,intDegree_polynomial]
        rw [show Q.intDegree=D.natDegree from intDegree_polynomial]
        have H := mem_degreeLT.mp P.2; have hn := (natDegree_lt_iff_degree_lt h).mpr H
        rw [nd]; omega
    · rintro ⟨h,⟨q,e⟩⟩; have qn : q≠0 := by rintro rfl; simp [mon.ne_zero] at e
      have dim : (z.num*q).degree<(d+1:ℕ) := by
        apply lt_of_le_of_lt degree_le_natDegree; apply WithBot.coe_lt_coe.mpr
        change (z.num*q).natDegree<d+1
        have A := natDegree_mul z.denom_ne_zero qn
        rw [←e,nd] at A; dsimp [intDegree] at h
        have U := natDegree_mul_le (p := z.num) (q := q); omega
      refine ⟨⟨z.num*q,mem_degreeLT.mpr dim⟩,?_⟩
      change algebraMap _ _ (z.num*q)/Q=z
      symm; apply (num_mul_eq_mul_denom_iff mon.ne_zero).mp; rw [e]; ring
  · let e := LinearEquiv.ofInjective M inj
    let b := (Pi.basisFun k (Fin (d+1))).map ((degreeLTEquiv k _).symm.trans e)
    refine ⟨b,?_,by simpa using finrank_eq_card_basis b⟩; intro i
    have E : ((degreeLTEquiv k _).symm ((Pi.basisFun k _) i)).val=Polynomial.X^i.val := by
      let V : degreeLT k (d+1) := ⟨Polynomial.X^i.val,mem_degreeLT.mpr (by
        rw [degree_X_pow]; exact WithBot.coe_lt_coe.mpr i.isLt)⟩
      suffices h : (degreeLTEquiv k _).symm ((Pi.basisFun k _) i)=V from congrArg Subtype.val h
      apply (degreeLTEquiv k _).injective; rw [LinearEquiv.apply_symm_apply]
      funext j; change ((Pi.basisFun k _) i) j=(Polynomial.X^i.val : k[X]).coeff j.val
      rw [Pi.basisFun_apply,coeff_X_pow]; by_cases e : i=j
      · subst j; simp
      · simp [Pi.single_eq_of_ne (Ne.symm e),show j.val≠i.val from fun h => e (Fin.ext h.symm)]
    change algebraMap _ _ ((degreeLTEquiv k _).symm ((Pi.basisFun k _) i)).val/Q=_
    rw [E,map_pow,RatFunc.algebraMap_X]

end RatFunc

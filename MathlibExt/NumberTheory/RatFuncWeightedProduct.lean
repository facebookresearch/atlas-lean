/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# The degree-weighted product formula for a rational function

## References

* Keith Conrad, *Ostrowski's theorem for F(T)*, Theorem 7 and Examples 1 and 8.
-/

namespace RatFunc
open Polynomial UniqueFactorizationMonoid

private lemma factor_sum {K : Type*} [Field K] [DecidableEq K] (f : K[X])
    (s : Finset K[X]) (h : (normalizedFactors f).toFinset ⊆ s) :
    ∑ π ∈ s, π.natDegree*(normalizedFactors f).count π = f.natDegree := by
  classical
  rw [← sum_natDegree_normalizedFactors f,Finset.sum_multiset_map_count]
  symm; apply Finset.sum_subset_zero_on_sdiff h
  · intro i hi
    have hn : i ∉ normalizedFactors f := fun h =>
      (Finset.mem_sdiff.mp hi).2 (Multiset.mem_toFinset.mpr h)
    simp [Multiset.count_eq_zero.mpr hn]
  · intro i _; simp [mul_comm]

open Classical in
/-- **The degree-weighted product formula on a rational function field.**
Let $r$ be a rational function over a field $K$ and let $c$ be a positive real number. Let $N$ and
$D$ be the multisets of monic irreducible factors, with multiplicity, of the numerator and of the
denominator of the reduced fraction of $r$; let $S$ be the finite set of primes occurring in $N$ or
in $D$; and let $\operatorname{ord}_\pi r$ be the multiplicity of $\pi$ in $N$ minus its
multiplicity in $D$. Then $\operatorname{ord}_\pi r = 0$ for every $\pi \notin S$, and
$c^{-\deg r} \prod_{\pi \in S} c^{\deg \pi \cdot \operatorname{ord}_\pi r} = 1$, where $\deg r$
is the degree of the numerator minus the degree of the denominator. The hypotheses $r \neq 0$ and
$c < 1$ are Conrad's (they make each factor an absolute value of a nonzero element); the identity
itself does not need them.

Source: Keith Conrad, [*Ostrowski's theorem for F(T)*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/ostrowskiF(T).pdf), Theorem 7, p. 3. -/
public theorem ratfunc_degree_weighted_product_formula {K : Type*} [Field K] (r : RatFunc K)
    (_hr : r ≠ 0) (c : ℝ) (hc : 0 < c) (_hc' : c < 1) :
    let N := normalizedFactors r.num; let D := normalizedFactors r.denom
    let S := N.toFinset ∪ D.toFinset
    let ord := fun π : K[X] => (N.count π : ℤ) - D.count π
    (∀ π ∉ S, ord π = 0) ∧
      c ^ (-r.intDegree) * (∏ π ∈ S, c ^ ((π.natDegree : ℤ) * ord π)) = 1 := by
  classical
  intro N D S ord
  constructor
  · intro π hn
    have nh : π ∉ N := fun h => hn (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr h))
    have dh : π ∉ D := fun h => hn (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr h))
    simp [ord,Multiset.count_eq_zero.mpr nh,Multiset.count_eq_zero.mpr dh]
  · have a := factor_sum r.num S Finset.subset_union_left
    have b := factor_sum r.denom S Finset.subset_union_right
    have H : ∑ π ∈ S, ((π.natDegree : ℤ)*ord π) = r.intDegree := by
      simp only [ord,mul_sub,Finset.sum_sub_distrib,intDegree]
      exact congrArg₂ (· - ·) (by exact_mod_cast a) (by exact_mod_cast b)
    have Pw (s : Finset K[X]) : (∏ π ∈ s, c ^ ((π.natDegree : ℤ)*ord π)) =
        c ^ (∑ π ∈ s, ((π.natDegree : ℤ)*ord π)) := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s h ih => rw [Finset.prod_insert h,Finset.sum_insert h,ih,zpow_add₀ hc.ne']
    rw [Pw,H,←zpow_add₀ hc.ne']; simp

-- In Conrad's Examples 1 and 8, the two numeric identities below are the unweighted and the
-- degree-weighted products for $T^3+T$ with $c = 1/2$; this declaration does not state that link.
/-- **Factorization and degrees of the cubic $T^3+T$ over $\mathbb{Q}$.**
In $\mathbb{Q}[T]$, the monic irreducible factors of $f = T^3+T$, with multiplicity, are $T$ and
$q = T^2+1$, each once; $f$ has degree $3$ and $q$ has degree $2$; and
$2^{\deg f} \cdot \tfrac12 \cdot \tfrac12 = 2$ and
$2^{\deg f} \cdot \tfrac12 \cdot (\tfrac12)^{\deg q} = 1$.

Source: Keith Conrad, [*Ostrowski's theorem for F(T)*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/ostrowskiF(T).pdf), Examples 1 and 8, pp. 1, 3. -/
public theorem cubic_product_normalization_example :
    let f : ℚ[X] := Polynomial.X^3+Polynomial.X
    let q : ℚ[X] := Polynomial.X^2+1
    normalizedFactors f = {Polynomial.X,q} ∧ f.natDegree=3 ∧ q.natDegree=2 ∧
      (2:ℚ)^f.natDegree*(1/2)*(1/2)=2 ∧ (2:ℚ)^f.natDegree*(1/2)*(1/2)^q.natDegree=1 := by
  intro f q
  have dq : q.natDegree=2 := by dsimp [q]; compute_degree!
  have ir : Irreducible q := irreducible_of_degree_le_three_of_not_isRoot (by simp [dq]) (by
    intro t ht; change Polynomial.eval t q=0 at ht; simp [q] at ht; nlinarith [sq_nonneg t])
  have mon : q.Monic := by dsimp [q]; monicity!
  have e : f=Polynomial.X*q := by dsimp [f,q]; ring
  have dn : f.natDegree=3 := by dsimp [f]; compute_degree!
  refine ⟨?_,dn,dq,by norm_num [dn],by norm_num [dn,dq]⟩
  rw [e,normalizedFactors_mul Polynomial.X_ne_zero ir.ne_zero,
    normalizedFactors_irreducible irreducible_X,normalizedFactors_irreducible ir,
    mon.normalize_eq_self,monic_X.normalize_eq_self]; rfl

end RatFunc

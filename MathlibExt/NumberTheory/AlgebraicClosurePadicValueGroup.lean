/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.Padics.PadicNorm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic

/-!
# The full value group of a prolongation of the rational p-adic absolute value

## References

* J. S. Milne, *Algebraic Number Theory*, Remark 7.7.
-/

namespace AbsoluteValue
open Filter Topology Polynomial
private lemma two_terms {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hu : IsNonarchimedean v) (s : Finset ℕ) (f : ℕ → K) (hs : s.Nonempty)
    (nz : ∀ i ∈ s, f i ≠ 0) (zero : ∑ i ∈ s, f i = 0) :
    ∃ i∈s, ∃ j∈s, i≠j ∧ v (f i)=v (f j) := by
  classical
  obtain ⟨i,hi,largest⟩ := s.exists_max_image (fun i => v (f i)) hs
  have vs : v (f i)>0 := v.pos (nz i hi)
  by_contra! h
  have sub (j) (hj : j∈s.erase i) : v (f j)<v (f i) := by
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hj
    exact lt_of_le_of_ne (largest j mem) (Ne.symm (h i hi j mem ne.symm))
  have bound (t : Finset ℕ) (ht : t⊆s.erase i) : v (∑ j∈t,f j)<v (f i) := by
    induction t using Finset.induction_on with
    | empty => simpa using vs
    | insert a t ha ih =>
      rw [Finset.sum_insert ha]; exact (hu _ _).trans_lt
        (max_lt (sub a (ht (Finset.mem_insert_self ..)))
          (ih (Finset.Subset.trans (Finset.subset_insert ..) ht)))
  have eq := (s.sum_erase_add f hi).trans zero
  have hh := congrArg v (eq_neg_of_add_eq_zero_left eq)
  rw [v.map_neg] at hh; exact (bound _ (by rfl)).ne hh
private lemma log_power {p : ℕ} {K : Type*} [Field K] [Algebra ℚ K]
    (v : AbsoluteValue K ℝ) (extend : ∀ q : ℚ, v (algebraMap ℚ K q)=(padicNorm p q:ℝ))
    (q : ℚ) (hq : q≠0) : Real.log (v (algebraMap ℚ K q)) =
      -(padicValRat p q:ℝ)*Real.log (p:ℝ) := by
  rw [extend,padicNorm.eq_zpow_of_ne_zero hq]; push_cast; rw [Real.log_zpow]; push_cast; ring

/-- **A p-adic absolute value on the algebraic closure of the rationals has value group p^ℚ.**
Let $p$ be a prime and $v$ a nonarchimedean absolute value on the algebraic closure of
$\mathbb{Q}$ that extends the normalised $p$-adic absolute value on $\mathbb{Q}$ (so
$v(p) = 1/p$). Then the values of $v$ on nonzero elements are exactly the powers $p^r$ with
$r \in \mathbb{Q}$, and there are nonzero elements $a_n$ ($n \ge 0$) with
$v(a_n) = p^{-1/(n+1)}$; these values are distinct from $1$ and tend to $1$.

Source: J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf),
v3.08, Remark 7.7, p. 107. -/
public theorem algebraic_closure_rational_padic_value_group (p : ℕ) [Fact p.Prime]
    (v : AbsoluteValue (AlgebraicClosure ℚ) ℝ) (hu : IsNonarchimedean v)
    (extend : ∀ q : ℚ, v (algebraMap ℚ _ q)=(padicNorm p q:ℝ)) :
    Set.range (fun x : (AlgebraicClosure ℚ)ˣ => v x.val) =
        Set.range (fun r : ℚ => (p:ℝ)^(r:ℝ)) ∧
      ∃ a : ℕ → (AlgebraicClosure ℚ)ˣ,
        (∀ n, v (a n).val=(p:ℝ)^(-1/((n:ℝ)+1)) ∧ v (a n).val≠1) ∧
        Tendsto (fun n => v (a n).val) atTop (𝓝 1) := by
  classical
  let K := AlgebraicClosure ℚ
  have prime := Fact.out (p := p.Prime)
  have pp : 0<(p:ℝ) := by exact_mod_cast prime.pos
  have po : 1<(p:ℝ) := by exact_mod_cast prime.one_lt
  have realization (r : ℚ) : ∃ x : Kˣ, v x.val=(p:ℝ)^(r:ℝ) := by
    let y : ℚ := (p:ℚ)^(-r.num)
    have ny : y≠0 := zpow_ne_zero _ (Nat.cast_ne_zero.mpr prime.ne_zero)
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ K y) r.den_pos
    have z0 : z≠0 := fun he => ((algebraMap ℚ K).injective.ne ny) (by
      rw [←hz,he,zero_pow r.den_ne_zero,map_zero])
    refine ⟨Units.mk0 z z0,?_⟩
    change v z=(p:ℝ)^(r:ℝ)
    apply (Real.rpow_left_inj (v.nonneg _) (Real.rpow_nonneg pp.le _)
      (by exact_mod_cast r.den_ne_zero : (r.den:ℝ)≠0)).mp
    rw [Real.rpow_natCast,←v.map_pow,hz,extend,←Real.rpow_mul pp.le]
    have rat : (r:ℝ)*r.den=r.num := by
      have h := r.num_div_den
      have := (div_eq_iff (Nat.cast_ne_zero.mpr r.den_ne_zero)).mp h
      exact_mod_cast this.symm
    rw [rat,Real.rpow_intCast]; dsimp [y]; rw [padicNorm.eq_zpow_of_ne_zero ny,
      padicValRat.zpow,padicValRat.self prime.one_lt]; push_cast; simp
  constructor
  · ext w; constructor
    · rintro ⟨x,rfl⟩; let g := minpoly ℚ x.val
      have integral := Algebra.IsIntegral.isIntegral (R := ℚ) x.val
      have terms := two_terms v hu g.support (fun i => algebraMap ℚ K (g.coeff i)*x.val^i)
        (Polynomial.support_nonempty.mpr (minpoly.ne_zero integral)) (by
          intro i hi; exact mul_ne_zero
            ((map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr (Polynomial.mem_support_iff.mp hi))
            (pow_ne_zero _ x.ne_zero)) (by
          simpa only [Polynomial.aeval_def,Polynomial.eval₂_eq_sum,Polynomial.sum] using
            minpoly.aeval ℚ x.val)
      obtain ⟨i,hi,j,hj,ne,e⟩ := terms
      have iz := Polynomial.mem_support_iff.mp hi; have jz := Polynomial.mem_support_iff.mp hj
      have eq := congrArg Real.log e
      have coeffnz (i) (h : g.coeff i≠0) : v (algebraMap ℚ K (g.coeff i))≠0 :=
        (v.pos ((map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr h)).ne'
      have powpos (i : ℕ) := (pow_pos (v.pos x.ne_zero) i).ne'
      simp only [map_mul,map_pow,Real.log_mul (coeffnz i iz) (powpos i),
        Real.log_mul (coeffnz j jz) (powpos j),Real.log_pow] at eq
      rw [log_power (K := K) v extend _ iz,log_power (K := K) v extend _ jz] at eq
      let u := padicValRat p (g.coeff i)-padicValRat p (g.coeff j)
      let r : ℚ := (u:ℚ)/((i:ℚ)-j)
      refine ⟨r,?_⟩; apply Real.log_injOn_pos (Real.rpow_pos_of_pos pp _) (v.pos x.ne_zero)
      rw [Real.log_rpow pp]; have en : (i:ℝ)-j≠0 := sub_ne_zero.mpr (by exact_mod_cast ne)
      change (((u:ℚ)/((i:ℚ)-j):ℚ):ℝ)*Real.log p=_; push_cast; dsimp [u]
      push_cast; field_simp; linarith
    · rintro ⟨r,rfl⟩; exact realization r
  · choose a ha using fun n : ℕ => realization (-1/((n:ℚ)+1))
    have val (n : ℕ) : v (a n).val=(p:ℝ)^(-1/((n:ℝ)+1)) := by simpa using ha n
    refine ⟨a,fun n => ⟨val n,?_⟩,?_⟩
    · rw [val,←Real.rpow_zero (p:ℝ)]; apply (Real.rpow_right_inj pp po.ne').not.mpr
      exact div_ne_zero (by norm_num) (by positivity)
    · simp_rw [val]; have t := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
      simpa only [Function.comp_def,neg_zero,neg_div,Real.rpow_zero] using
        ((Real.continuous_const_rpow (a := (p:ℝ)) pp.ne').continuousAt).tendsto.comp t
end AbsoluteValue

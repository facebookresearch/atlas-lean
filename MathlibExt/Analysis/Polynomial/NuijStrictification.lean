/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Nuij's derivative perturbation of a real-rooted polynomial -/

public noncomputable section
namespace Polynomial
open Real Finset Filter

/-- **Nuij's univariate derivative perturbation.** For a real parameter $s$, set
$T_s p=p+sp'$ on real polynomials.

Source: A. Leykin and D. Plaumann, *Determinantal representations of hyperbolic curves via
polynomial homotopy continuation*, [arXiv:1212.3506v3](https://arxiv.org/pdf/1212.3506v3),
§2.1, p. 5, the operator with the spatial variables fixed, following Nuij [12] (not read). -/
@[expose] def nuijStep (s : ℝ) (p : ℝ[X]) : ℝ[X] := p + C s * p.derivative

namespace Nuij
private lemma degree (p : ℝ[X]) (d : 0 < p.natDegree) (s : ℝ) :
    (nuijStep s p).natDegree = p.natDegree :=
  natDegree_add_eq_left_of_natDegree_lt ((natDegree_C_mul_le ..).trans_lt
    (natDegree_derivative_lt d.ne'))

private lemma old (p : ℝ[X]) (pn : p ≠ 0) {s : ℝ} (sn : s ≠ 0) {a : ℝ} (ha : a ∈ p.roots) :
    (nuijStep s p).rootMultiplicity a = p.rootMultiplicity a - 1 := by
  obtain ⟨u, e, hu⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd pn a
  have pos := (rootMultiplicity_pos pn).mpr (isRoot_of_mem_roots ha)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [hn] at e ⊢
  let l : ℝ[X] := X - C a
  let v := l * u + C s * (C ((n + 1 : ℕ) : ℝ) * u + l * u.derivative)
  have un : u.eval a ≠ 0 := fun h ↦ hu (dvd_iff_isRoot.mpr h)
  have vn : v.eval a ≠ 0 := by simp [v, l, sn, un, Nat.cast_add_one_ne_zero]
  have ne : l ^ n * v ≠ 0 := mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _))
    (fun h ↦ vn (by simp [h]))
  have eq : nuijStep s p = l ^ n * v := by
    rw [nuijStep, e, derivative_mul, derivative_pow]
    simp only [derivative_sub, derivative_X, derivative_C, sub_zero, mul_one, Nat.succ_sub_one]
    dsimp [v, l]; rw [pow_succ]; simp only [map_natCast]; ring
  rw [eq, rootMultiplicity_mul ne, rootMultiplicity_eq_zero vn, add_zero]
  exact rootMultiplicity_X_sub_C_pow _ _

-- The r−1 gaps give r−1 roots outside the old root set; the old roots account for d−r.
private lemma splits (p : ℝ[X]) (d : 0 < p.natDegree) (sp : p.Splits) {s : ℝ} (sn : s ≠ 0) :
    (nuijStep s p).Splits := by
  classical
  let q := nuijStep s p; let S := p.roots.toFinset; let T := q.roots.toFinset
  have pn := ne_zero_of_natDegree_gt d
  have deg : q.natDegree = p.natDegree := degree p d s
  have qn := ne_zero_of_natDegree_gt (show 0 < q.natDegree by omega)
  let g (x : ℝ) := Real.exp (x / s) * p.eval x
  have deriv (x : ℝ) : HasDerivAt g (Real.exp (x / s) / s * q.eval x) x := by
    have h := (((hasDerivAt_id x).div_const s).exp).mul (p.hasDerivAt x)
    change HasDerivAt g _ x at h
    convert h using 1
    simp only [id_eq, q, nuijStep, eval_add, eval_mul, eval_C]; field_simp
  have gaps : S.card ≤ (T \ S).card + 1 := by
    apply card_le_sdiff_of_interleaved; intro a ha b hb ab _
    have za := (isRoot_of_mem_roots (Multiset.mem_toFinset.mp ha)).eq_zero
    have zb := (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hb)).eq_zero
    obtain ⟨z, iz, h⟩ := exists_deriv_eq_zero ab
      (fun t _ ↦ (deriv t).continuousAt.continuousWithinAt) (show g a = g b by simp [g, za, zb])
    rw [(deriv z).deriv] at h
    exact ⟨z, Multiset.mem_toFinset.mpr ((mem_roots qn).mpr
      ((mul_eq_zero.mp h).resolve_left (div_ne_zero (Real.exp_ne_zero _) sn))), iz⟩
  have oldCount : p.roots.card = (∑ a ∈ S, q.roots.count a) + S.card := by
    rw [← Multiset.toFinset_sum_count_eq p.roots]; change ∑ a ∈ S, _ = _
    rw [Finset.card_eq_sum_ones, ← sum_add_distrib]; apply sum_congr rfl; intro a ha
    have ha' := Multiset.mem_toFinset.mp ha
    have sub : q.rootMultiplicity a = p.rootMultiplicity a - 1 := old p pn sn ha'
    have pos := Multiset.count_pos.mpr ha'
    simp only [count_roots] at *; omega
  have newCount : (T \ S).card ≤ ∑ a ∈ T \ S, q.roots.count a := by
    rw [Finset.card_eq_sum_ones]; exact sum_le_sum fun a ha ↦
      Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (mem_sdiff.mp ha).1)
  have total : (∑ a ∈ S, q.roots.count a) + (∑ a ∈ T \ S, q.roots.count a) = q.roots.card := by
    rw [← sum_union Finset.disjoint_sdiff, union_sdiff_self_eq_union,
      ← Multiset.toFinset_sum_count_eq]
    exact (sum_subset subset_union_right (fun a _ ha ↦ Multiset.count_eq_zero.mpr
      (fun h ↦ ha (Multiset.mem_toFinset.mpr h)))).symm
  obtain ⟨f, _, df, empty⟩ := q.exists_prod_multiset_X_sub_C_mul
  have dp := sp.natDegree_eq_card_roots
  have lin : f.Splits := .of_natDegree_le_one (by omega)
  have h := lin.natDegree_eq_card_roots; rw [empty, Multiset.card_zero] at h
  change q.Splits; apply splits_iff_card_roots.mpr; omega

-- Off its poles, a nonempty sum of reciprocal linear factors has strictly negative derivative.
private lemma log_deriv (m : Multiset ℝ) {y : ℝ} (hy : y ∉ m) :
    ∃ t : ℝ, HasDerivAt (fun x : ℝ ↦ (m.map (fun a ↦ 1 / (x - a))).sum) t y ∧
      t ≤ 0 ∧ (m ≠ 0 → t < 0) := by
  induction m using Multiset.induction_on with
  | empty => exact ⟨0, by simpa using hasDerivAt_const y (0 : ℝ), le_rfl, by simp⟩
  | cons a m ih =>
    simp only [Multiset.mem_cons, not_or] at hy
    obtain ⟨t, ht, tn, _⟩ := ih hy.2
    have inv := ((hasDerivAt_id y).sub_const a).inv (sub_ne_zero.mpr hy.1)
    have neg : -1 / (y - a) ^ 2 + t < 0 := add_neg_of_neg_of_nonpos
      (div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_ne_zero (sub_ne_zero.mpr hy.1))) tn
    refine ⟨_, ?_, neg.le, fun _ ↦ neg⟩
    simpa [one_div, Pi.inv_apply] using inv.fun_add ht

private lemma simple (p : ℝ[X]) (d : 0 < p.natDegree) (sp : p.Splits) {s : ℝ} (sn : s ≠ 0)
    {a : ℝ} (new : a ∈ (nuijStep s p).roots) (out : a ∉ p.roots) :
    (nuijStep s p).rootMultiplicity a = 1 := by
  let q := nuijStep s p; let L (x : ℝ) := (p.roots.map (fun r ↦ 1 / (x - r))).sum
  have pn := ne_zero_of_natDegree_gt d
  have qn : q ≠ 0 := ne_zero_of_natDegree_gt ((degree p d s).symm ▸ d)
  have pa : p.eval a ≠ 0 := fun h ↦ out ((mem_roots pn).mpr h)
  have qa : q.eval a = 0 := (isRoot_of_mem_roots new).eq_zero
  have eq (x : ℝ) (hx : p.eval x ≠ 0) : q.eval x = p.eval x * (1 + s * L x) := by
    simp only [q, nuijStep, eval_add, eval_mul, eval_C, L, sp.eval_derivative_eq_eval_mul_sum hx]
    ring
  have fac := (mul_eq_zero.mp ((eq a pa).symm.trans qa)).resolve_left pa
  obtain ⟨t, ht, _, lt⟩ := log_deriv p.roots out
  have tn := (lt (by intro h; have df := sp.natDegree_eq_card_roots; simp_all)).ne
  have hd := (p.hasDerivAt a).mul (((ht.const_mul s).const_add 1))
  have same : (fun x ↦ p.eval x * (1 + s * L x)) =ᶠ[nhds a] (fun x ↦ q.eval x) := by
    filter_upwards [p.continuous.continuousAt.eventually_ne pa] with x hx using (eq x hx).symm
  have dq := ((hd.congr_of_eventuallyEq same.symm).unique (q.hasDerivAt a))
  have nq : q.derivative.eval a ≠ 0 := by
    rw [← dq]; change _ * (1 + s * L a) + _ ≠ 0; rw [fac, mul_zero, zero_add]
    exact mul_ne_zero pa (mul_ne_zero sn tn)
  have le : ¬1 < q.rootMultiplicity a := fun bad ↦
    nq ((one_lt_rootMultiplicity_iff_isRoot qn).mp bad).2
  have pos : 0 < q.rootMultiplicity a := (rootMultiplicity_pos qn).mpr (isRoot_of_mem_roots new)
  change q.rootMultiplicity a = 1; omega
end Nuij

/-- **One Nuij perturbation.** If $p$ has positive degree and splits over the reals, then for
$s\ne0$, $T_sp=p+sp'$ has the same degree and splits over the reals. Each old real root of
multiplicity $m$ has multiplicity $m-1$ afterward, and every new root has multiplicity one.

Source: A. Leykin and D. Plaumann, *Determinantal representations of hyperbolic curves via
polynomial homotopy continuation*, [arXiv:1212.3506v3](https://arxiv.org/pdf/1212.3506v3),
§2.1, pp. 5–6, Proposition 2.1 (Nuij [12], not read), for preservation of hyperbolicity by
the derivative perturbation. The proof of Theorem 2.10,
[p. 9](https://arxiv.org/pdf/1212.3506v3#page=9), gives the corresponding factorization at $t=0$.
The exact multiplicity at every old root and simplicity of every new root are proved here. -/
theorem nuijStep_splits_multiplicity (p : ℝ[X]) (hd : 0 < p.natDegree) (sp : p.Splits)
    {s : ℝ} (hs : s ≠ 0) : (nuijStep s p).natDegree = p.natDegree ∧ (nuijStep s p).Splits ∧
      (∀ a ∈ p.roots, (nuijStep s p).rootMultiplicity a = p.rootMultiplicity a - 1) ∧
      (∀ a ∈ (nuijStep s p).roots, a ∉ p.roots → (nuijStep s p).rootMultiplicity a = 1) :=
  ⟨Nuij.degree p hd s, Nuij.splits p hd sp hs,
    fun _ h ↦ Nuij.old p (ne_zero_of_natDegree_gt hd) hs h, fun _ h ↦ Nuij.simple p hd sp hs h⟩

/-- **Strictification by iterated Nuij steps.** Fix $s\in\mathbb R\setminus\{0\}$ and write
$T_s f=f+sf'$. If $p$ is real-rooted of degree $d\ge1$, then $T_s^{\,d-1}p$ has degree $d$ and
$d$ distinct real roots.

Source: A. Leykin and D. Plaumann, *Determinantal representations of hyperbolic curves via
polynomial homotopy continuation*, [arXiv:1212.3506v3](https://arxiv.org/pdf/1212.3506v3),
§2.1, pp. 5–6, Proposition 2.1, following Nuij [12] (not read), for the strictly hyperbolic
part of the Nuij path using $d$-fold operators. The $d-1$ univariate bound is proved here. -/
theorem nuijStep_iterate_strict (p : ℝ[X]) (hd : 0 < p.natDegree) (sp : p.Splits)
    {s : ℝ} (hs : s ≠ 0) : let q := (nuijStep s)^[p.natDegree - 1] p
    q.natDegree = p.natDegree ∧ q.Splits ∧ q.roots.Nodup := by
  have iter (n : ℕ) : let q := (nuijStep s)^[n] p
      q.natDegree = p.natDegree ∧ q.Splits ∧
        ∀ a, q.rootMultiplicity a ≤ max 1 (p.natDegree - n) := by
    induction n with
    | zero =>
      refine ⟨rfl, sp, fun a ↦ ?_⟩
      have h := Multiset.count_le_card a p.roots
      rw [count_roots, ← sp.natDegree_eq_card_roots] at h
      exact h.trans (le_max_right ..)
    | succ n ih =>
      let q := (nuijStep s)^[n] p
      obtain ⟨deg, roots, bound⟩ := ih
      obtain ⟨stepdeg, split, old, new⟩ := nuijStep_splits_multiplicity q (deg ▸ hd) roots hs
      rw [Function.iterate_succ_apply']; refine ⟨stepdeg.trans deg, split, fun a ↦ ?_⟩
      by_cases mem : a ∈ q.roots
      · rw [old a mem]; have h : q.rootMultiplicity a ≤ max 1 (p.natDegree - n) := bound a; omega
      by_cases now : a ∈ (nuijStep s q).roots
      · rw [new a now mem]; exact le_max_left ..
      · rw [← count_roots, Multiset.count_eq_zero.mpr now]; omega
  obtain ⟨deg, rr, count⟩ := iter (p.natDegree - 1)
  refine ⟨deg, rr, Multiset.nodup_iff_count_le_one.mpr fun a ↦ ?_⟩
  rw [count_roots]; have h := count a; omega

end Polynomial

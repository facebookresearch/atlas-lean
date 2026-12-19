/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The refined Laguerre inequality and its equality cases -/

public noncomputable section
namespace Polynomial
namespace RefinedLaguerre
private abbrev Q (p : ℝ[X]) (r : ℝ) := p /ₘ (X - C r)
private abbrev gap (p : ℝ[X]) (x : ℝ) :=
  ((p.natDegree : ℝ) - 1) * (p.derivative.eval x) ^ 2 -
    p.natDegree * p.eval x * p.derivative.derivative.eval x

-- The logarithmic-derivative numerator, as a polynomial identity valid even at a root.
private lemma first {p : ℝ[X]} (sp : p.Splits) : p.derivative = (p.roots.map (Q p)).sum := by
  classical
  let f (r : ℝ) : ℝ[X] := X - C r
  let c := C p.leadingCoeff
  have fac : p = c * (p.roots.map f).prod := sp.eq_prod_roots
  conv_lhs => rw [fac, derivative_mul, show c.derivative = 0 from derivative_C, zero_mul,
    zero_add, derivative_prod, ← Multiset.sum_map_mul_left]
  apply congrArg Multiset.sum; apply Multiset.map_congr rfl; intro r hr
  have del : f r * ((p.roots.erase r).map f).prod = (p.roots.map f).prod :=
    Multiset.prod_map_erase hr
  have recover : f r * (c * ((p.roots.erase r).map f).prod) = p := by
    rw [mul_left_comm, del, ← fac]
  rw [show (f r).derivative = 1 from derivative_X_sub_C r, mul_one]
  exact (mul_divByMonic_cancel_left _ (monic_X_sub_C r)).symm.trans
    (congrArg (fun g : ℝ[X] ↦ g /ₘ (X - C r)) recover)

private lemma second {p : ℝ[X]} (sp : p.Splits) (x : ℝ) :
    p.eval x * p.derivative.derivative.eval x =
      (p.derivative.eval x) ^ 2 - (p.roots.map (fun r ↦ ((Q p r).eval x) ^ 2)).sum := by
  let q (r : ℝ) := (Q p r).eval x
  have d := first sp
  have d1 : p.derivative.eval x = (p.roots.map q).sum := by
    rw [d, eval_multisetSum, Multiset.map_map]; rfl
  have d2 : p.derivative.derivative.eval x =
      (p.roots.map (fun r ↦ (Q p r).derivative.eval x)).sum := by
    conv_lhs => rw [d, map_multiset_sum, eval_multisetSum, Multiset.map_map, Multiset.map_map]
    rfl
  rw [d2, ← Multiset.sum_map_mul_left]
  have e (r : ℝ) (hr : r ∈ p.roots) : p.eval x * (Q p r).derivative.eval x =
      p.derivative.eval x * q r - (q r) ^ 2 := by
    have fac := mul_divByMonic_eq_iff_isRoot.mpr (isRoot_of_mem_roots hr)
    have a := congrArg (eval x) fac
    have b := congrArg (fun g : ℝ[X] ↦ g.derivative.eval x) fac
    simp only [eval_mul, eval_sub, eval_X, eval_C] at a
    change (x - r) * q r = p.eval x at a
    simp only [derivative_mul, derivative_X_sub_C, one_mul, eval_add, eval_mul,
      eval_sub, eval_X, eval_C] at b
    rw [← a, ← b]; change _ = (q r + _ * _) * q r - _; ring
  rw [Multiset.map_congr rfl e]
  have sub (s : Multiset ℝ) : (s.map (fun r ↦ p.derivative.eval x * q r - (q r) ^ 2)).sum =
      p.derivative.eval x * (s.map q).sum - (s.map (fun r ↦ (q r) ^ 2)).sum := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih]; ring
  rw [sub, ← d1]; ring

private lemma centered (s : Multiset ℝ) (q : ℝ → ℝ) (d v : ℝ) :
    (s.map (fun r ↦ (d * q r - v) ^ 2)).sum = d ^ 2 * (s.map (fun r ↦ (q r) ^ 2)).sum -
      2 * d * v * (s.map q).sum + s.card * v ^ 2 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, ih]; push_cast; ring

end RefinedLaguerre

open RefinedLaguerre in
/-- **A sum of squares for the refined Laguerre expression.** For a real polynomial $p$ of
degree $d$ splitting over the reals, put $Q_r=p/(X-r)$ for each root $r$, with its multiplicity.
At every real $x$, $d((d-1)p'(x)^2-dp(x)p''(x))=\sum_r(dQ_r(x)-p'(x))^2$.
The quotients are polynomials, so this identity also holds at a root of $p$. For $p=0$ we use
$d=0$ and the empty sum.

Source: A. Gribinski, *A notion of entropy on the roots of polynomials*, 2023 preprint, read in
[arXiv:1907.12826v6](https://arxiv.org/pdf/1907.12826v6). Gribinski assumes $p$ monic on p. 1.
Corollary 2.3 (§2, p. 7) gives nonnegativity and strictness for simple roots in degree $d\ge2$.
Immediately before the corollary, Gribinski notes that the expression vanishes identically when
all roots coincide. The centered sum-of-squares identity and its nonmonic form (the expression
scales by $c^2$ under $p\mapsto cp$ for $c\ne0$) are proved here. -/
theorem refined_laguerre_sum_squares (p : ℝ[X]) (sp : p.Splits) (x : ℝ) :
    let d : ℝ := p.natDegree
    d * ((d - 1) * (p.derivative.eval x) ^ 2 - d * p.eval x * p.derivative.derivative.eval x) =
      (p.roots.map (fun r ↦ (d * (p /ₘ (X - C r)).eval x - p.derivative.eval x) ^ 2)).sum := by
  dsimp only
  have d1 : p.derivative.eval x = (p.roots.map (fun r ↦ (Q p r).eval x)).sum := by
    conv_lhs => rw [first sp, eval_multisetSum, Multiset.map_map]
    rfl
  have d2 := second sp x
  rw [centered, ← d1, ← sp.natDegree_eq_card_roots]; linear_combination -(p.natDegree : ℝ) ^ 2 * d2

open RefinedLaguerre in
/-- **The refined Laguerre inequality with its equality criterion.** Let $p$ be a degree-$d$
real polynomial with only real roots, $d\ge2$. At every real $x$ the quantity
$(d-1)p'(x)^2-dp(x)p''(x)$ is nonnegative. It is zero precisely if $x$ is a multiple root
of $p$ or all roots of $p$ coincide. In the latter case it is zero at every real $x$.

Source: A. Gribinski, *A notion of entropy on the roots of polynomials*, 2023 preprint, read in
[arXiv:1907.12826v6](https://arxiv.org/pdf/1907.12826v6). Gribinski assumes $p$ monic on p. 1.
Corollary 2.3 (§2, p. 7) gives the inequality and strictness for simple roots in degree $d\ge2$.
The preceding paragraph notes that the expression vanishes identically when all roots coincide.
The full pointwise equality criterion and the extension to nonmonic polynomials, for which
$G_{cp}=c^2G_p$ when $c\ne0$, are proved here. -/
theorem refined_laguerre_nonneg_and_eq_zero_iff (p : ℝ[X]) (hd : 2 ≤ p.natDegree)
    (sp : p.Splits) (x : ℝ) :
    let d : ℝ := p.natDegree
    let G := (d - 1) * (p.derivative.eval x) ^ 2 - d * p.eval x * p.derivative.derivative.eval x
    0 ≤ G ∧ (G = 0 ↔ 1 < p.rootMultiplicity x ∨ ∃ a : ℝ, ∀ r ∈ p.roots, r = a) := by
  classical
  let d : ℝ := p.natDegree
  let q (r : ℝ) := (Q p r).eval x
  let v := p.derivative.eval x
  let s := p.roots
  let G := gap p x
  have pos : 0 < d := by dsimp [d]; exact_mod_cast (show 0 < p.natDegree by omega)
  have dgt : 1 < d := by dsimp [d]; exact_mod_cast (show 1 < p.natDegree by omega)
  have pn := ne_zero_of_natDegree_gt (show 0 < p.natDegree by omega)
  have id : d * G = (s.map (fun r ↦ (d * q r - v) ^ 2)).sum := refined_laguerre_sum_squares p sp x
  have nn : ∀ y ∈ s.map (fun r ↦ (d * q r - v) ^ 2), 0 ≤ y := by
    simp only [Multiset.mem_map]; rintro y ⟨r, _, rfl⟩; exact sq_nonneg _
  have nonneg : 0 ≤ G := nonneg_of_mul_nonneg_right (id ▸ Multiset.sum_nonneg nn) pos
  change 0 ≤ G ∧ _; refine ⟨nonneg, ?_⟩
  have prod (r) (hr : r ∈ s) : (x - r) * q r = p.eval x := by
    have eq := mul_divByMonic_eq_iff_isRoot.mpr (isRoot_of_mem_roots hr)
    simpa [q, eval_mul] using congrArg (eval x) eq
  constructor
  · intro zero; change G = 0 at zero
    by_cases root : p.eval x = 0
    · left; apply (one_lt_rootMultiplicity_iff_isRoot pn).mpr
      refine ⟨root, ?_⟩; change v = 0
      have e : (d - 1) * v ^ 2 = 0 := by simpa [G, gap, d, v, root] using zero
      have vsq := (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr dgt.ne')
      exact (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp vsq
    · right
      obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero (sp.roots_ne_zero (by omega))
      have each := Multiset.all_zero_of_le_zero_le_of_sum_eq_zero nn
        (by rw [← id, zero, mul_zero])
      have eq (r) (hr : r ∈ s) : d * q r = v := by
        have h := each _ (Multiset.mem_map_of_mem (fun t ↦ (d * q t - v) ^ 2) hr)
        nlinarith [sq_nonneg (d * q r - v)]
      refine ⟨a, fun r hr ↦ ?_⟩
      have same := mul_left_cancel₀ pos.ne' ((eq r hr).trans (eq a ha).symm)
      have qa : q a ≠ 0 := by intro z; apply root; rw [← prod a ha, z, mul_zero]
      have pa := prod r hr; rw [same] at pa
      have := mul_right_cancel₀ qa (pa.trans (prod a ha).symm); linarith
  · rintro (mult | ⟨a, ha⟩)
    · obtain ⟨h0, h1⟩ := (one_lt_rootMultiplicity_iff_isRoot pn).mp mult
      change gap p x = 0; simp [gap, h0.eq_zero, h1.eq_zero]
    · have first' : (s.map q).sum = v := by
        change _ = p.derivative.eval x
        conv_rhs => rw [first sp, eval_multisetSum, Multiset.map_map]
        rfl
      have eqmap : s.map q = s.map (fun _ ↦ q a) :=
        Multiset.map_congr rfl (fun r hr ↦ congrArg q (ha r hr))
      have mean : d * q a = v := by
        simpa [eqmap, d, s, ← sp.natDegree_eq_card_roots, nsmul_eq_mul] using first'
      have zs : (s.map (fun r ↦ (d * q r - v) ^ 2)).sum = 0 := by
        have eq : s.map (fun r ↦ (d * q r - v) ^ 2) = s.map (fun _ ↦ (0 : ℝ)) := by
          apply Multiset.map_congr rfl; intro r hr; rw [ha r hr, mean]; simp
        rw [eq]; simp
      exact (mul_eq_zero.mp (id.trans zs)).resolve_left pos.ne'

end Polynomial

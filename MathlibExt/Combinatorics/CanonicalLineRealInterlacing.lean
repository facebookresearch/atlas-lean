/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.CanonicalLineInterlacing
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Sequences

/-!
# Real interlacing and coefficientwise limits

For coefficientwise convergence to nonzero limit polynomials, if the degrees eventually equal
those of the respective limits, the real root coordinates are bounded. A common subsequence of
both lists converges, preserving the weak inequalities. Evaluating the factorizations identifies
both limit lists with the roots, counted with multiplicity, of the corresponding limit
polynomials. This proves the fixed-degree form of Fisk's Corollary 1.41 used in Kölbl's
Proposition 3, without requiring the roots to be distinct.
-/

namespace MetaMathlibExt

open Filter Polynomial
open scoped BigOperators

@[expose] public noncomputable section

/-- **Real interlacing.** Let $f$ and $g$ be real polynomials. Then $f$ interlaces $g$ when $f$ and
$g$ are nonzero with $\deg g = \deg f + 1$, the real roots of $f$, listed with multiplicity, are
exactly $a_1 \le \dots \le a_d$ where $d = \deg f$, the real roots of $g$, listed with
multiplicity, are exactly $b_1 \le \dots \le b_{d+1}$ (so all roots of $f$ and $g$ are real), and
the roots alternate as $b_1 \le a_1 \le b_2 \le a_2 \le \dots \le a_d \le b_{d+1}$.

Source: Max Kölbl, *Properties of Ehrhart Polynomials Whose Roots Lie on the Canonical Line*,
INTEGERS 25 (2025), Article A68, definition of real interlacing.
-/
public def RealInterlaces (f g : Polynomial ℝ) : Prop :=
  f ≠ 0 ∧ g ≠ 0 ∧ f.natDegree + 1 = g.natDegree ∧
    ∃ as bs : List ℝ,
      (as : Multiset ℝ) = f.roots ∧ (bs : Multiset ℝ) = g.roots ∧
        as.length = f.natDegree ∧ bs.length = g.natDegree ∧
        List.Pairwise (· ≤ ·) as ∧ List.Pairwise (· ≤ ·) bs ∧
        ListInterlaces (· ≤ ·) as bs

/-- **Real-rooted polynomials.** A real polynomial $f$ has only real roots when $f \ne 0$ and the
number of real roots of $f$, counted with multiplicity, equals the degree of $f$.

Source: Max Kölbl, *Properties of Ehrhart Polynomials Whose Roots Lie on the Canonical Line*,
INTEGERS 25 (2025), Article A68, Proposition 2 (quoting Fisk, Lemma 1.26).
-/
public def HasOnlyRealRoots (f : Polynomial ℝ) : Prop :=
  f ≠ 0 ∧ f.roots.card = f.natDegree

/-- **Alternating lists of equal length.** Let $r$ be a binary relation on a type $\alpha$ and
let $n \ge 0$. A list $(a_1, \dots, a_n)$ alternates with a list $(b_1, \dots, b_n)$ with
respect to $r$ when
$a_1 \mathrel{r} b_1 \mathrel{r} a_2 \mathrel{r} \cdots \mathrel{r} a_n \mathrel{r} b_n$,
that is, $a_k \mathrel{r} b_k$ for $1 \le k \le n$ and $b_k \mathrel{r} a_{k+1}$ for
$1 \le k < n$. Two empty lists alternate, and lists of different lengths never alternate.

Source: Steve Fisk, *Polynomials, roots, and interlacing*,
[§1.1, (1.1.1), pp. 2–3](https://arxiv.org/pdf/math/0612833#page=15), for weak alternation of two real root
lists in one orientation; the formulation for a binary relation is defined here.
-/
public def ListAlternates {α : Type*} (r : α → α → Prop) : List α → List α → Prop
  | [], [] => True
  | [a], [b] => r a b
  | a :: a' :: as, b :: bs => r a b ∧ r b a' ∧ ListAlternates r (a' :: as) bs
  | _, _ => False

/-- **Alternating roots of equal-degree real polynomials.** Let $f$ and $g$ be real polynomials.
Their roots alternate when $f$ and $g$ are nonzero of the same degree $n$, the real roots of $f$,
counted with multiplicity, are exactly $a_1 \le \dots \le a_n$, those of $g$ are exactly
$b_1 \le \dots \le b_n$ (so all roots of $f$ and $g$ are real), and either
$a_1 \le b_1 \le a_2 \le b_2 \le \dots \le a_n \le b_n$ or
$b_1 \le a_1 \le b_2 \le a_2 \le \dots \le b_n \le a_n$.

Source: Steve Fisk, *Polynomials, roots, and interlacing*,
[§1.1, (1.1.1), pp. 2–3](https://arxiv.org/pdf/math/0612833#page=15), for weak alternation of real root lists.
Here either orientation is permitted.
-/
public def RealAlternates (f g : Polynomial ℝ) : Prop :=
  f ≠ 0 ∧ g ≠ 0 ∧ f.natDegree = g.natDegree ∧
    ∃ as bs : List ℝ,
      (as : Multiset ℝ) = f.roots ∧ (bs : Multiset ℝ) = g.roots ∧
        as.length = f.natDegree ∧ bs.length = g.natDegree ∧
        List.Pairwise (· ≤ ·) as ∧ List.Pairwise (· ≤ ·) bs ∧
        (ListAlternates (· ≤ ·) as bs ∨ ListAlternates (· ≤ ·) bs as)

private lemma tendsto_leadingCoeff_of_coeffwise {ps : ℕ → Polynomial ℝ} {p : Polynomial ℝ}
    (hconv : ∀ k, Tendsto (fun n => (ps n).coeff k) atTop (nhds (p.coeff k)))
    (hdeg : ∀ᶠ n in atTop, (ps n).natDegree = p.natDegree) :
    Tendsto (fun n => (ps n).leadingCoeff) atTop (nhds p.leadingCoeff) := by
  rw [← coeff_natDegree (p := p)]
  refine (hconv p.natDegree).congr' (hdeg.mono ?_)
  intro n hn
  rw [← hn, coeff_natDegree]

private lemma tendsto_eval_of_coeffwise {ps : ℕ → Polynomial ℝ} {p : Polynomial ℝ}
    (hconv : ∀ k, Tendsto (fun n => (ps n).coeff k) atTop (nhds (p.coeff k)))
    (hdeg : ∀ᶠ n in atTop, (ps n).natDegree = p.natDegree) (x : ℝ) :
    Tendsto (fun n => (ps n).eval x) atTop (nhds (p.eval x)) := by
  rw [eval_eq_sum_range]
  have hsum := tendsto_finsetSum (Finset.range (p.natDegree + 1))
    (fun k _ => (hconv k).mul_const (x ^ k))
  exact hsum.congr' (hdeg.mono fun n hn =>
    (eval_eq_sum_range' (by rw [hn]; exact Nat.lt_succ_self _) x).symm)

-- Bound the Cauchy supremum by a finite sum whose normalized terms have limits.
private lemma eventually_roots_norm_le {ps : ℕ → Polynomial ℝ} {p : Polynomial ℝ}
    (hp : p ≠ 0)
    (hconv : ∀ k, Tendsto (fun n => (ps n).coeff k) atTop (nhds (p.coeff k)))
    (hdeg : ∀ᶠ n in atTop, (ps n).natDegree = p.natDegree) :
    ∃ R : ℝ, ∀ᶠ n in atTop, ∀ x ∈ (ps n).roots, ‖x‖ ≤ R := by
  let total (q : Polynomial ℝ) : ℝ := ∑ k ∈ Finset.range p.natDegree, ‖q.coeff k‖
  let bound (q : Polynomial ℝ) : ℝ := total q / ‖q.leadingCoeff‖ + 1
  have hc : ‖p.leadingCoeff‖ ≠ 0 := norm_ne_zero_iff.mpr (leadingCoeff_ne_zero.mpr hp)
  have htotal : Tendsto (fun n => total (ps n)) atTop (nhds (total p)) :=
    tendsto_finsetSum _ (fun k _ => (hconv k).norm)
  have hb : Tendsto (fun n => bound (ps n)) atTop (nhds (bound p)) :=
    (htotal.div (tendsto_leadingCoeff_of_coeffwise hconv hdeg).norm hc).add_const 1
  refine ⟨bound p + 1, ?_⟩
  have hnear : ∀ᶠ n in atTop, bound (ps n) < bound p + 1 :=
    hb.eventually_lt tendsto_const_nhds (lt_add_of_pos_right _ zero_lt_one)
  filter_upwards [hdeg, hnear] with n hn hnear x hx
  have hsup : (Finset.range (ps n).natDegree).sup (fun k => ‖(ps n).coeff k‖₊) ≤
      ∑ k ∈ Finset.range p.natDegree, ‖(ps n).coeff k‖₊ := by
    rw [hn]
    exact Finset.sup_le fun k hk =>
      Finset.single_le_sum (f := fun j => ‖(ps n).coeff j‖₊) (fun _ _ => zero_le) hk
  have hroot := (isRoot_of_mem_roots hx).norm_lt_cauchyBound (ne_zero_of_mem_roots hx)
  have hroot' : ‖x‖ < ↑((ps n).cauchyBound) := by exact_mod_cast hroot
  refine hroot'.le.trans (le_trans ?_ hnear.le)
  unfold cauchyBound bound total
  push_cast
  gcongr
  simpa only [NNReal.coe_sum, coe_nnNorm] using (NNReal.coe_le_coe.mpr hsup)

private lemma ofFn_getD_of_length {d : ℕ} {l : List ℝ} (h : l.length = d) :
    List.ofFn (fun i : Fin d => l.getD i.val 0) = l := by
  subst d
  calc
    _ = List.ofFn (fun i : Fin l.length => l[i.val]) := by
      congr 1
      funext i
      exact List.getD_eq_getElem l 0 i.isLt
    _ = l := List.ofFn_getElem

private lemma interlaces_ofFn_iff {d : ℕ} (a : Fin d → ℝ) (b : Fin (d + 1) → ℝ) :
    ListInterlaces (· ≤ ·) (List.ofFn a) (List.ofFn b) ↔
      ∀ i : Fin d, b i.castSucc ≤ a i ∧ a i ≤ b i.succ := by
  induction d with
  | zero => simp [List.ofFn_succ, ListInterlaces]
  | succ d ih =>
    rw [List.ofFn_succ (f := a), List.ofFn_succ (f := b)]
    rw [List.ofFn_succ (f := fun i : Fin (d + 1) => b i.succ)]
    change (b 0 ≤ a 0 ∧ a 0 ≤ b (Fin.succ 0) ∧
      ListInterlaces (· ≤ ·) (List.ofFn fun i : Fin d => a i.succ)
        (b (Fin.succ 0) :: List.ofFn fun i : Fin d => b i.succ.succ)) ↔ _
    rw [← List.ofFn_succ (f := fun i : Fin (d + 1) => b i.succ), ih, Fin.forall_fin_succ]
    simp only [Fin.castSucc_zero, Fin.castSucc_succ, and_assoc]

private lemma eval_root_factors {d : ℕ} (c : ℝ) (u : Fin d → ℝ) (x : ℝ) :
    (C c * ((List.ofFn u : Multiset ℝ).map fun r => X - C r).prod).eval x =
      c * ∏ i, (x - u i) := by
  simp [List.map_ofFn, List.prod_ofFn, eval_prod]

-- Identify the limit at every evaluation point, then recover its multiset of roots.
private lemma roots_eq_of_converging_positions {d : ℕ}
    {ps : ℕ → Polynomial ℝ} {p : Polynomial ℝ} {u : ℕ → Fin d → ℝ} {v : Fin d → ℝ}
    (hp : p ≠ 0) (hroot : ∀ n, HasOnlyRealRoots (ps n))
    (hconv : ∀ k, Tendsto (fun n => (ps n).coeff k) atTop (nhds (p.coeff k)))
    (hdeg : ∀ᶠ n in atTop, (ps n).natDegree = p.natDegree)
    (hpos : ∀ᶠ n in atTop, (List.ofFn (u n) : Multiset ℝ) = (ps n).roots)
    (hv : ∀ i, Tendsto (fun n => u n i) atTop (nhds (v i))) :
    (List.ofFn v : Multiset ℝ) = p.roots := by
  let q := C p.leadingCoeff * ((List.ofFn v : Multiset ℝ).map fun r => X - C r).prod
  have hpq : p = q := by
    apply Polynomial.funext
    intro x
    have hprod : Tendsto (fun n => ∏ i, (x - u n i)) atTop (nhds (∏ i, (x - v i))) :=
      tendsto_finsetProd _ fun i _ => tendsto_const_nhds.sub (hv i)
    have h₁ := (tendsto_leadingCoeff_of_coeffwise hconv hdeg).mul hprod
    have h₂ : Tendsto (fun n => (ps n).eval x) atTop (nhds (q.eval x)) := by
      rw [show q.eval x = _ from eval_root_factors _ _ x]
      refine h₁.congr' (hpos.mono fun n hn => ?_)
      rw [← eval_root_factors, hn, C_leadingCoeff_mul_prod_multiset_X_sub_C (hroot n).2]
    exact tendsto_nhds_unique (tendsto_eval_of_coeffwise hconv hdeg x) h₂
  rw [hpq, show q = _ from rfl, roots_C_mul _ (leadingCoeff_ne_zero.mpr hp),
    roots_multiset_prod_X_sub_C]

private lemma positions_mem_roots {p : Polynomial ℝ} {d : ℕ} {u : Fin d → ℝ}
    (h : (List.ofFn u : Multiset ℝ) = p.roots) (i : Fin d) : u i ∈ p.roots := by
  rw [← h, Multiset.mem_coe, List.mem_ofFn']
  exact ⟨i, rfl⟩

private lemma sorted_limit_positions {d : ℕ} {u : ℕ → Fin d → ℝ} {v : Fin d → ℝ}
    (hu : ∀ᶠ n in atTop, (List.ofFn (u n)).Pairwise (· ≤ ·))
    (hv : ∀ i, Tendsto (fun n => u n i) atTop (nhds (v i))) :
    (List.ofFn v).Pairwise (· ≤ ·) := by
  refine List.pairwise_ofFn.mpr fun i j hij => le_of_tendsto_of_tendsto (hv i) (hv j) ?_
  exact hu.mono fun _ hh => List.pairwise_ofFn.mp hh hij

/-- **Coefficientwise limits preserve real interlacing.** Let $(f_n)$ and $(g_n)$ be sequences
of real polynomials with only real roots, and let $f$ and $g$ be nonzero real polynomials such
that, for every $k$, the coefficient of $X^k$ in $f_n$ tends to that in $f$ and the coefficient
of $X^k$ in $g_n$ tends to that in $g$ as $n \to \infty$. Suppose that for all sufficiently
large $n$ the degree of $f_n$ equals the degree of $f$ and the degree of $g_n$ equals the degree
of $g$, and that $f_n$ interlaces $g_n$ for every $n$, in the sense of real interlacing. Then $f$
interlaces $g$.

Source: Max Kölbl, *Properties of Ehrhart Polynomials Whose Roots Lie on the Canonical Line*,
INTEGERS 25 (2025), Article A68, Proposition 3 (quoting Fisk, Corollary 1.41).
-/
public theorem coefficientwise_limit_interlaces
    (fs gs : ℕ → Polynomial ℝ) (f g : Polynomial ℝ)
    (hfs : ∀ n, HasOnlyRealRoots (fs n)) (hgs : ∀ n, HasOnlyRealRoots (gs n))
    (hfconv : ∀ k, Tendsto (fun n => (fs n).coeff k) atTop (nhds (f.coeff k)))
    (hgconv : ∀ k, Tendsto (fun n => (gs n).coeff k) atTop (nhds (g.coeff k)))
    (hf0 : f ≠ 0) (hg0 : g ≠ 0)
    (hfdeg : ∀ᶠ n in atTop, (fs n).natDegree = f.natDegree)
    (hgdeg : ∀ᶠ n in atTop, (gs n).natDegree = g.natDegree)
    (hint : ∀ n, RealInterlaces (fs n) (gs n)) :
    RealInterlaces f g := by
  have hdegrees : f.natDegree + 1 = g.natDegree := by
    obtain ⟨n, hfn, hgn⟩ := (hfdeg.and hgdeg).exists
    simpa only [hfn, hgn] using (hint n).2.2.1
  choose as bs has hbs hal hbl hasort hbsort hab using fun n => (hint n).2.2.2
  let a (n : ℕ) (i : Fin f.natDegree) := (as n).getD i.val 0
  let b (n : ℕ) (i : Fin (f.natDegree + 1)) := (bs n).getD i.val 0
  have halist : ∀ᶠ n in atTop, List.ofFn (a n) = as n :=
    hfdeg.mono fun n hn => ofFn_getD_of_length ((hal n).trans hn)
  have hblist : ∀ᶠ n in atTop, List.ofFn (b n) = bs n :=
    hgdeg.mono fun n hn => ofFn_getD_of_length ((hbl n).trans (hn.trans hdegrees.symm))
  have ham : ∀ᶠ n in atTop, (List.ofFn (a n) : Multiset ℝ) = (fs n).roots :=
    halist.mono fun n hn => by simpa only [hn] using has n
  have hbm : ∀ᶠ n in atTop, (List.ofFn (b n) : Multiset ℝ) = (gs n).roots :=
    hblist.mono fun n hn => by simpa only [hn] using hbs n
  obtain ⟨R, hR⟩ := eventually_roots_norm_le hf0 hfconv hfdeg
  obtain ⟨S, hS⟩ := eventually_roots_norm_le hg0 hgconv hgdeg
  let M := max R S
  let rootsAt (n : ℕ) : Fin f.natDegree ⊕ Fin (f.natDegree + 1) → ℝ :=
    Sum.elim (a n) (b n)
  let box : Set (Fin f.natDegree ⊕ Fin (f.natDegree + 1) → ℝ) :=
    {u | ∀ i, u i ∈ Set.Icc (-M) M}
  have hcompact : IsCompact box := isCompact_pi_infinite (fun _ => isCompact_Icc)
  have hbox : ∀ᶠ n in atTop, rootsAt n ∈ box := by
    filter_upwards [ham, hbm, hR, hS] with n ha hb hfr hgr
    intro i
    cases i with
    | inl j =>
      change -M ≤ a n j ∧ a n j ≤ M
      have hj : ‖a n j‖ ≤ M := (hfr _ (positions_mem_roots ha j)).trans (le_max_left R S)
      rw [Real.norm_eq_abs] at hj
      exact abs_le.mp hj
    | inr j =>
      change -M ≤ b n j ∧ b n j ≤ M
      have hj : ‖b n j‖ ≤ M := (hgr _ (positions_mem_roots hb j)).trans (le_max_right R S)
      rw [Real.norm_eq_abs] at hj
      exact abs_le.mp hj
  obtain ⟨v, _, φ, hφ, hlim⟩ := hcompact.tendsto_subseq' hbox.frequently
  have hφtop : Tendsto φ atTop atTop := hφ.tendsto_atTop
  let a' (i : Fin f.natDegree) := v (Sum.inl i)
  let b' (i : Fin (f.natDegree + 1)) := v (Sum.inr i)
  have ha' (i : Fin f.natDegree) : Tendsto (fun n => a (φ n) i) atTop (nhds (a' i)) :=
    tendsto_pi_nhds.mp hlim (Sum.inl i)
  have hb' (i : Fin (f.natDegree + 1)) : Tendsto (fun n => b (φ n) i) atTop (nhds (b' i)) :=
    tendsto_pi_nhds.mp hlim (Sum.inr i)
  have haf : (List.ofFn a' : Multiset ℝ) = f.roots :=
    roots_eq_of_converging_positions hf0 (fun n => hfs (φ n))
      (fun k => (hfconv k).comp hφtop) (hφtop.eventually hfdeg)
      (hφtop.eventually ham) ha'
  have hbg : (List.ofFn b' : Multiset ℝ) = g.roots :=
    roots_eq_of_converging_positions hg0 (fun n => hgs (φ n))
      (fun k => (hgconv k).comp hφtop) (hφtop.eventually hgdeg)
      (hφtop.eventually hbm) hb'
  have haSorted : (List.ofFn a').Pairwise (· ≤ ·) :=
    sorted_limit_positions ((hφtop.eventually halist).mono fun n hn =>
      by simpa only [hn] using hasort (φ n)) ha'
  have hbSorted : (List.ofFn b').Pairwise (· ≤ ·) :=
    sorted_limit_positions ((hφtop.eventually hblist).mono fun n hn =>
      by simpa only [hn] using hbsort (φ n)) hb'
  refine ⟨hf0, hg0, hdegrees, List.ofFn a', List.ofFn b', haf, hbg,
    List.length_ofFn, List.length_ofFn.trans hdegrees, haSorted, hbSorted, ?_⟩
  refine (interlaces_ofFn_iff a' b').mpr fun i => ?_
  have hpair : ∀ᶠ n in atTop,
      b (φ n) i.castSucc ≤ a (φ n) i ∧ a (φ n) i ≤ b (φ n) i.succ := by
    filter_upwards [hφtop.eventually halist, hφtop.eventually hblist] with n hla hlb
    apply (interlaces_ofFn_iff (a (φ n)) (b (φ n))).mp _ i
    simpa only [hla, hlb] using hab (φ n)
  exact ⟨le_of_tendsto_of_tendsto (hb' i.castSucc) (ha' i) (hpair.mono fun _ h => h.1),
    le_of_tendsto_of_tendsto (ha' i) (hb' i.succ) (hpair.mono fun _ h => h.2)⟩

end

end MetaMathlibExt

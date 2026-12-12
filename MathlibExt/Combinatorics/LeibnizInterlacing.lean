/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.CanonicalLineRealInterlacing
-- Reuse the indexed characterization of the existing list interlacing predicate.
import all MathlibExt.Combinatorics.CanonicalLineRealInterlacing

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.List.Sort
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The degree-difference interlacings in the Leibniz rule

Multiplication by the same real-rooted factor inserts the same roots into both ordered
lists. The two cross products therefore have both a common lower and a common upper
interlacer. The roots of their sum lie between corresponding roots of the summands:
first separate adjacent intervals and apply the intermediate value theorem in each,
then pass to the limit to retain multiplicities when intervals touch.
-/

namespace MetaMathlibExt.LeibnizInterlacing

open Polynomial Filter Topology

private noncomputable abbrev put := List.orderedInsert (α := ℝ) (· ≤ ·)

private lemma put_ms (x : ℝ) (l : List ℝ) : (put x l : Multiset ℝ) = {x} + (l : Multiset ℝ) :=
  Multiset.coe_eq_coe.mpr (List.perm_orderedInsert _ _ _)

private lemma put_inter (x : ℝ) (as bs : List ℝ) (h : ListInterlaces (· ≤ ·) as bs) :
    ListInterlaces (· ≤ ·) (put x as) (put x bs) := by
  induction as generalizing bs with
  | nil =>
    rcases bs with _ | ⟨b, _ | ⟨c, bs⟩⟩ <;> try contradiction
    by_cases h : x ≤ b <;> simp [put, h, ListInterlaces, le_of_not_ge]
  | cons a as ih =>
    rcases bs with _ | ⟨b, _ | ⟨c, bs⟩⟩ <;> try contradiction
    obtain ⟨hba, hac, ht⟩ := h
    unfold put
    by_cases hxb : x ≤ b
    · simp only [List.orderedInsert_cons, ite_eq_left hxb,
        ite_eq_left (hxb.trans hba)]
      exact ⟨le_rfl, hxb, hba, hac, ht⟩
    · rw [List.orderedInsert_cons (· ≤ ·) x b (c :: bs), ite_eq_right hxb,
        List.orderedInsert_cons (· ≤ ·) x a as]
      by_cases hxa : x ≤ a
      · rw [ite_eq_left hxa, List.orderedInsert_cons (· ≤ ·) x c bs, ite_eq_left (hxa.trans hac)]
        exact ⟨le_of_not_ge hxb, le_rfl, hxa, hac, ht⟩
      · rw [ite_eq_right hxa]; have hi := ih (c :: bs) ht; unfold put at hi
        by_cases hxc : x ≤ c
        · rw [List.orderedInsert_cons (· ≤ ·) x c bs, ite_eq_left hxc] at hi ⊢
          exact ⟨hba, le_of_not_ge hxa, hi⟩
        · rw [List.orderedInsert_cons (· ≤ ·) x c bs, ite_eq_right hxc] at hi ⊢
          exact ⟨hba, hac, hi⟩

private lemma merge_inter (c as bs : List ℝ) (h : ListInterlaces (· ≤ ·) as bs)
    (ha : as.Pairwise (· ≤ ·)) (hb : bs.Pairwise (· ≤ ·)) :
    ∃ a b : List ℝ, (a : Multiset ℝ) = (as : Multiset ℝ) + c ∧
      (b : Multiset ℝ) = (bs : Multiset ℝ) + c ∧ a.Pairwise (· ≤ ·) ∧ b.Pairwise (· ≤ ·) ∧
      ListInterlaces (· ≤ ·) a b := by
  induction c with
  | nil => exact ⟨as, bs, by simp, by simp, ha, hb, h⟩
  | cons x c ih =>
    obtain ⟨a, b, ea, eb, sa, sb, hh⟩ := ih
    refine ⟨put x a, put x b, ?_, ?_, List.Pairwise.orderedInsert _ _ sa,
      List.Pairwise.orderedInsert _ _ sb, put_inter _ _ _ hh⟩
    all_goals simp only [put_ms, ← Multiset.cons_coe, ← Multiset.singleton_add, ea, eb]; ac_rfl

private lemma inter_mul {a b c : ℝ[X]} (h : RealInterlaces a b) (hc : HasOnlyRealRoots c) :
    RealInterlaces (a * c) (b * c) := by
  obtain ⟨an, bn, hd, as, bs, ea, eb, la, lb, sa, sb, hh⟩ := h
  obtain ⟨A, B, hA, hB, SA, SB, H⟩ := merge_inter c.roots.toList as bs hh sa sb
  simp only [Multiset.coe_toList, ea, eb] at hA hB
  refine ⟨mul_ne_zero an hc.1, mul_ne_zero bn hc.1, ?_, A, B, ?_, ?_, ?_, ?_, SA, SB, H⟩
  · rw [natDegree_mul an hc.1, natDegree_mul bn hc.1]; omega
  · rwa [roots_mul (mul_ne_zero an hc.1)]
  · rwa [roots_mul (mul_ne_zero bn hc.1)]
  · have card := congrArg Multiset.card hA; rw [← ea, Multiset.card_add, hc.2] at card
    simpa [natDegree_mul an hc.1, la] using card
  · have card := congrArg Multiset.card hB; rw [← eb, Multiset.card_add, hc.2] at card
    simpa [natDegree_mul bn hc.1, lb] using card

private noncomputable def poly {d : ℕ} (k : ℝ) (a : Fin d → ℝ) := C k * ∏ i, (X - C (a i))

private lemma poly_eval {d : ℕ} (k : ℝ) (a : Fin d → ℝ) (x : ℝ) :
    (poly k a).eval x = k * ∏ i, (x - a i) := by simp [poly, eval_prod]

private lemma poly_as_list {d : ℕ} (k : ℝ) (a : Fin d → ℝ) :
    poly k a = C k * ((List.ofFn a : Multiset ℝ).map (fun r => X - C r)).prod := by
  simp [poly, List.map_ofFn, List.prod_ofFn]

private lemma poly_lc {d : ℕ} (k : ℝ) (a : Fin d → ℝ) : (poly k a).leadingCoeff = k := by
  simp [poly, leadingCoeff_mul, (monic_prod_X_sub_C a Finset.univ).leadingCoeff]

private lemma poly_deg {d : ℕ} {k : ℝ} (hk : k ≠ 0) (a : Fin d → ℝ) :
    (poly k a).degree = d := by
  rw [degree_eq_natDegree (leadingCoeff_ne_zero.mp (by rw [poly_lc]; exact hk)), poly,
    natDegree_C_mul hk,
    natDegree_prod _ _ (fun i _ => (monic_X_sub_C _).ne_zero)]
  simp

-- At the endpoints of slot i, all factors in the product of the two evaluations
-- have matching signs except the i-th pair. Thus the sum has a root in the slot.
private lemma strict_slots {d : ℕ} (a b : Fin d → ℝ) (c e : ℝ) (hc : 0 < c) (he : 0 < e)
    (sep : ∀ i j, i < j → max (a i) (b i) < min (a j) (b j)) :
    ∃ z : Fin d → ℝ, (∀ i, min (a i) (b i) ≤ z i ∧ z i ≤ max (a i) (b i)) ∧
      poly c a + poly e b = poly (c + e) z := by
  classical
  let p := poly c a + poly e b
  have roots (i : Fin d) : ∃ v ∈ Set.uIcc (a i) (b i), p.eval v = 0 := by
    let f (j : Fin d) := (a i - b j) * (b i - a j)
    have hprod : ∏ j, f j ≤ 0 := by
      rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)]
      apply mul_nonpos_of_nonpos_of_nonneg (by dsimp [f]; nlinarith [sq_nonneg (a i - b i)])
      apply Finset.prod_nonneg; intro j hj
      cases (Finset.ne_of_mem_erase hj).lt_or_gt with
      | inl h =>
        have h₁ := (max_lt_iff.mp (sep j i h)).1; have h₂ := (max_lt_iff.mp (sep j i h)).2
        exact mul_nonneg (sub_nonneg.mpr (lt_min_iff.mp h₂).1.le)
          (sub_nonneg.mpr (lt_min_iff.mp h₁).2.le)
      | inr h =>
        have h₁ := (max_lt_iff.mp (sep i j h)).1; have h₂ := (max_lt_iff.mp (sep i j h)).2
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (lt_min_iff.mp h₁).2.le)
          (sub_nonpos.mpr (lt_min_iff.mp h₂).1.le)
    have zero (u : Fin d → ℝ) : ∏ j, (u i - u j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
    have hsign : p.eval (a i) * p.eval (b i) ≤ 0 := by
      simp only [p, eval_add, poly_eval, zero, mul_zero, zero_add, add_zero]
      calc e * (∏ j, (a i - b j)) * (c * (∏ j, (b i - a j))) = (e * c) * ∏ j, f j := by
             simp only [f, Finset.prod_mul_distrib]; ring
           _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg he.le hc.le) hprod
    apply intermediate_value_uIcc p.continuous.continuousOn
    rw [Set.mem_uIcc]; rcases mul_nonpos_iff.mp hsign with h | h
    · exact .inr ⟨h.2, h.1⟩
    · exact .inl h
  choose z hz hv using roots
  have strict : StrictMono z := fun i j h => (hz i).2.trans_lt ((sep i j h).trans_le (hz j).1)
  have hd := poly_deg hc.ne' a; have hd' := poly_deg he.ne' b
  have hlc : (poly c a).leadingCoeff + (poly e b).leadingCoeff ≠ 0 := by
    rw [poly_lc, poly_lc]; positivity
  have lc : p.leadingCoeff = c + e := by
    dsimp only [p]; rw [leadingCoeff_add_of_degree_eq (hd.trans hd'.symm) hlc,
      poly_lc, poly_lc]
  have deg : p.degree = d := by
    dsimp only [p]; rw [degree_add_eq_of_leadingCoeff_add_ne_zero hlc, hd, hd', max_self]
  let S : Finset ℝ := ⟨List.ofFn z, List.nodup_ofFn.mpr strict.injective⟩
  have re : p.roots = S.val := roots_eq_of_degree_eq_card (by
    intro x hx; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (show x ∈ List.ofFn z from hx); exact hv i)
    (by change ((List.ofFn z).length : WithBot ℕ) = _; rw [List.length_ofFn, deg])
  refine ⟨z, hz,?_⟩
  change p = _; rw [poly_as_list, ← lc]
  have card : p.roots.card = p.natDegree := by rw [re, natDegree_eq_of_degree_eq_some deg]; simp [S]
  simpa only [re, S] using (C_leadingCoeff_mul_prod_multiset_X_sub_C card).symm

-- Separating neighboring slots by i/(n + 1) handles multiple roots without treating
-- a repeated endpoint as two applications of the intermediate value theorem.
private lemma weak_slots {d : ℕ} (a b : Fin d → ℝ) (c e : ℝ) (hc : 0 < c) (he : 0 < e)
    (sep : ∀ i j, i < j → max (a i) (b i) ≤ min (a j) (b j)) :
    ∃ z : Fin d → ℝ, (∀ i, min (a i) (b i) ≤ z i ∧ z i ≤ max (a i) (b i)) ∧
      poly c a + poly e b = poly (c + e) z := by
  let shift (n : ℕ) (i : Fin d) : ℝ := i.val * (1 / ((n : ℝ) + 1))
  let A (n : ℕ) (i : Fin d) := a i + shift n i
  let B (n : ℕ) (i : Fin d) := b i + shift n i
  have apart (n) (i j : Fin d) (h : i < j) : max (A n i) (B n i) < min (A n j) (B n j) := by
    have hs : shift n i < shift n j := mul_lt_mul_of_pos_right (by exact_mod_cast h) (by positivity)
    simpa only [A, B, max_add_add_right, min_add_add_right] using
      add_lt_add_of_le_of_lt (sep i j h) hs
  choose Z hb hz using fun n => strict_slots (A n) (B n) c e hc he (apart n)
  let v (n : ℕ) (i : Fin d) := Z n i - shift n i
  let box : Set (Fin d → ℝ) := {u | ∀ i, u i ∈ Set.Icc (min (a i) (b i)) (max (a i) (b i))}
  have compact : IsCompact box := isCompact_pi_infinite fun _ => isCompact_Icc
  have inside (n) : v n ∈ box := by
    intro i; have H := hb n i
    simp only [A, B, min_add_add_right, max_add_add_right] at H
    change _ ≤ Z n i - shift n i ∧ Z n i - shift n i ≤ _; constructor <;> linarith [H.1, H.2]
  obtain ⟨z, mem, φ, hm, lim⟩ := compact.tendsto_subseq inside
  have small (i : Fin d) : Tendsto (fun n => shift (φ n) i) atTop (𝓝 0) := by
    have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hm.tendsto_atTop
    simpa only [shift, Function.comp_apply, mul_zero] using ht.const_mul (i.val : ℝ)
  have lZ (i : Fin d) : Tendsto (fun n => Z (φ n) i) atTop (𝓝 (z i)) := by
    have hv : Tendsto (fun n => v (φ n) i) atTop (𝓝 (z i)) := tendsto_pi_nhds.mp lim i
    simpa only [v, sub_add_cancel, add_zero] using hv.add (small i)
  have lA (u : Fin d → ℝ) (i : Fin d) : Tendsto (fun n => u i + shift (φ n) i) atTop (𝓝 (u i)) := by
    simpa only [add_zero] using (small i).const_add (u i)
  have prodlim (k x : ℝ) (r : Fin d → ℝ) (U : ℕ → Fin d → ℝ)
      (h : ∀ i, Tendsto (fun n => U n i) atTop (𝓝 (r i))) :
      Tendsto (fun n => (poly k (U n)).eval x) atTop (𝓝 ((poly k r).eval x)) := by
    simp only [poly_eval]
    exact (tendsto_finsetProd _ (fun i _ => tendsto_const_nhds.sub (h i))).const_mul k
  refine ⟨z, mem, Polynomial.funext fun x => ?_⟩
  have lhs := (prodlim c x a (A ∘ φ) (lA a)).add (prodlim e x b (B ∘ φ) (lA b))
  have rhs := prodlim (c + e) x z (Z ∘ φ) lZ
  rw [eval_add]
  apply tendsto_nhds_unique _ rhs
  apply lhs.congr; intro n
  exact (eval_add ..).symm.trans (congrArg (fun p : ℝ[X] => p.eval x) (hz (φ n)))

private structure Frame {d : ℕ} (p : ℝ[X]) (a : Fin d → ℝ) : Prop where
  roots : (List.ofFn a : Multiset ℝ) = p.roots
  mono : Monotone a
  degree : p.natDegree = d

private lemma Frame.eq_poly {d : ℕ} {p : ℝ[X]} {a : Fin d → ℝ} (h : Frame p a) :
    p = poly p.leadingCoeff a := by
  rw [poly_as_list, h.roots, C_leadingCoeff_mul_prod_multiset_X_sub_C]
  rw [← h.roots, h.degree]; simp

private lemma Frame.unique {d : ℕ} {p : ℝ[X]} {a b : Fin d → ℝ} (h : Frame p a) (h' : Frame p b) :
    a = b := by
  apply List.ofFn_injective
  exact List.Perm.eq_of_pairwise' (List.pairwise_ofFn.mpr (fun _ _ e => h.mono e.le))
    (List.pairwise_ofFn.mpr (fun _ _ e => h'.mono e.le))
    (Multiset.coe_eq_coe.mp (h.roots.trans h'.roots.symm))

private abbrev Fits {d : ℕ} (a : Fin d → ℝ) (b : Fin (d + 1) → ℝ) :=
  ∀ i, b i.castSucc ≤ a i ∧ a i ≤ b i.succ

private lemma frames {u v : ℝ[X]} {n : ℕ} (h : RealInterlaces u v) (d : u.natDegree = n) :
    ∃ a : Fin n → ℝ, ∃ b : Fin (n + 1) → ℝ, Frame u a ∧ Frame v b ∧ Fits a b := by
  obtain ⟨_, _, hd, as, bs, ea, eb, la, lb, sa, sb, hh⟩ := h
  let a (i : Fin n) := as.getD i.val 0
  let b (i : Fin (n + 1)) := bs.getD i.val 0
  have ra : List.ofFn a = as := ofFn_getD_of_length (la.trans d)
  have rb : List.ofFn b = bs := ofFn_getD_of_length (by omega)
  rw [← ra] at sa ea hh; rw [← rb] at sb eb hh
  have mono {m : ℕ} {f : Fin m → ℝ} (hs : (List.ofFn f).Pairwise (· ≤ ·)) : Monotone f :=
    monotone_iff_forall_lt.mpr (fun _ _ hij => List.pairwise_ofFn.mp hs hij)
  exact ⟨a, b, ⟨ea, mono sa, d⟩, ⟨eb, mono sb, by omega⟩,(interlaces_ofFn_iff a b).mp hh⟩

private lemma inter_of_fits {n : ℕ} {u v : ℝ[X]} {a : Fin n → ℝ} {b : Fin (n + 1) → ℝ}
    (hu : u ≠ 0) (hv : v ≠ 0) (ha : Frame u a) (hb : Frame v b) (h : Fits a b) :
    RealInterlaces u v :=
  ⟨hu, hv, by rw [ha.degree, hb.degree], _, _, ha.roots, hb.roots,
    by simp [ha.degree], by simp [hb.degree],
    List.pairwise_ofFn.mpr (fun _ _ e => ha.mono e.le),
    List.pairwise_ofFn.mpr (fun _ _ e => hb.mono e.le),
    (interlaces_ofFn_iff a b).mpr h⟩

private lemma between_pair {l p q h : ℝ[X]} (hp : 0 < p.leadingCoeff) (hq : 0 < q.leadingCoeff)
    (lp : RealInterlaces l p) (lq : RealInterlaces l q) (ph : RealInterlaces p h)
    (qh : RealInterlaces q h) : RealInterlaces l (p + q) ∧ RealInterlaces (p + q) h ∧
      HasOnlyRealRoots (p + q) := by
  let m := l.natDegree
  obtain ⟨low, a, lowF, aF, la⟩ := frames (n := m) lp rfl
  obtain ⟨low', b, lowF', bF, lb⟩ := frames (n := m) lq rfl
  have el := lowF'.unique lowF; subst low'
  obtain ⟨a', top, fa', ft, atop⟩ := frames ph aF.degree
  have ea := fa'.unique aF; subst a'
  obtain ⟨b', top', fb', ft', btop⟩ := frames qh bF.degree
  have eb := fb'.unique bF; subst b'
  have et := ft'.unique ft; subst top'
  have sep (i j : Fin (m + 1)) (hij : i < j) : max (a i) (b i) ≤ min (a j) (b j) :=
    (max_le (atop i).2 (btop i).2).trans ((ft.mono (show i.succ ≤ j.castSucc from hij)).trans
      (le_min (atop j).1 (btop j).1))
  obtain ⟨z, hz, eq⟩ := weak_slots a b _ _ hp hq sep
  rw [← aF.eq_poly, ← bF.eq_poly] at eq
  have pos := add_pos hp hq
  have zF : Frame (p + q) z := by
    constructor
    · rw [eq, poly_as_list, roots_C_mul _ pos.ne', roots_multiset_prod_X_sub_C]
    · exact monotone_iff_forall_lt.mpr fun i j hij => (hz i).2.trans ((sep i j hij).trans (hz j).1)
    · rw [eq]; exact natDegree_eq_of_degree_eq_some (poly_deg pos.ne' z)
  have nz : p + q ≠ 0 := by rw [eq]; exact leadingCoeff_ne_zero.mp (by rw [poly_lc]; exact pos.ne')
  refine ⟨inter_of_fits lp.1 nz lowF zF ?_, inter_of_fits nz ph.2.1 zF ft ?_, nz, ?_⟩
  · intro i
    exact ⟨(hz _).2.trans (max_le (la i).1 (lb i).1), (le_min (la i).2 (lb i).2).trans (hz _).1⟩
  · intro i
    exact ⟨(le_min (atop i).1 (btop i).1).trans (hz i).1,
      (hz i).2.trans (max_le (atop i).2 (btop i).2)⟩
  · rw [← zF.roots, zF.degree]; simp

end MetaMathlibExt.LeibnizInterlacing

namespace MetaMathlibExt
open Polynomial

-- Keep the source's no-common-root hypothesis in the public interface; the proof does not use it.
/-- **Fisk's Leibniz rule for interlacing.** Let $f,f_1,g,g_1$ be real polynomials, each with
positive leading coefficient and only real roots. Suppose $f$ and $g$ have no common real root,
$f_1$ interlaces $f$, and $g_1$ interlaces $g$. Set $S=fg_1+f_1g$. Then $f_1g_1$ interlaces
$S$, $S$ interlaces $fg$, and $S$ has only real roots.

Here $p$ interlaces $q$ if both are nonzero and real-rooted, $\deg q=\deg p+1$, and their
roots in nondecreasing order, counted with multiplicity, satisfy $b_i\le a_i\le b_{i+1}$ for
$1\le i\le\deg p$, where $a_i$ belongs to $p$ and $b_i$ belongs to $q$.

Source claims: Kölbl, [Proposition 2, p. 6](https://math.colgate.edu/~integers/z68/z68.pdf#page=6),
says that the sum “in turn $\mathbb R$-interlaces $fg$, $fg_1$, and $f_1g$”. Fisk,
[Lemma 1.26, p. 16](https://arxiv.org/pdf/math/0612833v2#page=29), writes
“$f_1g,fg_1,fg\longleftarrow fg_1+f_1g\longleftarrow f_1g_1$”. The two comparisons with the
same-degree cross products do not hold in general, even if either order of alternation is allowed.

Source: Max Kölbl, *Properties of Ehrhart Polynomials Whose Roots Lie on the Canonical Line*,
INTEGERS 25 (2025), Article A68, [Definition 1 and Proposition 2, pp. 5–6](https://math.colgate.edu/~integers/z68/z68.pdf#page=5).
Only the two degree-difference comparisons and the real-rootedness conclusion are asserted here.

Source: Steve Fisk, *Polynomials, roots, and interlacing*,
[§1.1, (1.1.1), pp. 2–3](https://arxiv.org/pdf/math/0612833v2#page=15),
[Lemma 1.26, pp. 16–17](https://arxiv.org/pdf/math/0612833v2#page=29) (forward direction), and
[Lemma 1.31(1)–(2), pp. 18–19](https://arxiv.org/pdf/math/0612833v2#page=31) for positive sums with a common interlacer.
-/
public theorem leibniz_rule_interlacing (f f₁ g g₁ : Polynomial ℝ)
    (hflead : 0 < f.leadingCoeff) (hf₁lead : 0 < f₁.leadingCoeff)
    (hglead : 0 < g.leadingCoeff) (hg₁lead : 0 < g₁.leadingCoeff)
    (hfroot : HasOnlyRealRoots f) (hf₁root : HasOnlyRealRoots f₁)
    (hgroot : HasOnlyRealRoots g) (hg₁root : HasOnlyRealRoots g₁)
    (_hcoprime : ∀ x : ℝ, ¬(f.IsRoot x ∧ g.IsRoot x))
    (hfint : RealInterlaces f₁ f) (hgint : RealInterlaces g₁ g) :
    RealInterlaces (f₁ * g₁) (f * g₁ + f₁ * g) ∧
      RealInterlaces (f * g₁ + f₁ * g) (f * g) ∧
      HasOnlyRealRoots (f * g₁ + f₁ * g) := by
  apply LeibnizInterlacing.between_pair (p := f * g₁) (q := f₁ * g)
  · rw [leadingCoeff_mul]; exact mul_pos hflead hg₁lead
  · rw [leadingCoeff_mul]; exact mul_pos hf₁lead hglead
  · exact LeibnizInterlacing.inter_mul hfint hg₁root
  · simpa only [mul_comm f₁] using LeibnizInterlacing.inter_mul hgint hf₁root
  · simpa only [mul_comm f] using LeibnizInterlacing.inter_mul hgint hfroot
  · exact LeibnizInterlacing.inter_mul hfint hgroot

end MetaMathlibExt

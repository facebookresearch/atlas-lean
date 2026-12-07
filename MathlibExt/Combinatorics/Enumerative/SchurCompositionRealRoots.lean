/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Schur's composition theorem for real-rooted polynomials

Let `f = ∑ aₖ Xᵏ` and `g = ∑ cₖ Xᵏ` be real polynomials with only real zeros, the zeros of `g`
all on one side of the origin. Writing `T = x • D` for the derivative scaled by a complex number
`x`, the polynomial `∑ k! aₖ cₖ xᵏ` is the value at `0` of `g(T) f`, since `Dᵏ f (0) = k! aₖ`.

Factor `g = c Xᵉ ∏ (X - r)` with `r ≠ 0`, the `r` all of one sign. Then
`g(T) f = c xᵉ ∏ (T - r) (Dᵉ f)`. Take `x` in the open half-plane with `r · Im x < 0` for every
such `r`. If the zeros of `p` lie in the closed lower half-plane, so do the zeros of
`x p' - r p`: at a point `t` with `Im t ≥ 0` and `p(t) ≠ 0` the logarithmic derivative
`p'(t) / p(t) = ∑ 1 / (t - z)` has imaginary part `≤ 0`, while `r / x` has imaginary part `> 0`.
The same comparison at `t = 0` shows that each factor lowers the order of vanishing at `0` by
one, or keeps it at `0`. So either `Dᵉ f` vanishes at `0` to order at most the number of
factors, and then `∑ k! aₖ cₖ xᵏ ≠ 0` on that half-plane, or all the products `aₖ cₖ` vanish.
A real polynomial with no zeros in an open half-plane has only real zeros, because its zeros come
in conjugate pairs.
-/

@[expose] public section

namespace MetaMathlibExt

open Polynomial

/-- `Im (1 / (t - a)) ≤ 0` when `Im t ≥ 0` and `Im a ≤ 0`. -/
private lemma im_one_div_sub_nonpos {t a : ℂ} (ht : 0 ≤ t.im) (ha : a.im ≤ 0) :
    (1 / (t - a)).im ≤ 0 := by
  rw [one_div, Complex.inv_im, Complex.sub_im]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (Complex.normSq_nonneg _)

/-- `Im (1 / (t - a)) < 0` when `Im t > 0` and `Im a ≤ 0`. -/
private lemma im_one_div_sub_neg {t a : ℂ} (ht : 0 < t.im) (ha : a.im ≤ 0) :
    (1 / (t - a)).im < 0 := by
  have hne : t - a ≠ 0 := fun h => by
    have := congrArg Complex.im h
    rw [Complex.sub_im, Complex.zero_im] at this
    linarith
  rw [one_div, Complex.inv_im, Complex.sub_im]
  exact div_neg_of_neg_of_pos (by linarith) (Complex.normSq_pos.mpr hne)

private lemma im_sum_one_div_sub_nonpos {t : ℂ} (ht : 0 ≤ t.im) (s : Multiset ℂ)
    (hs : ∀ a ∈ s, a.im ≤ 0) : ((s.map fun a ↦ 1 / (t - a)).sum).im ≤ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Complex.add_im]
    exact add_nonpos (im_one_div_sub_nonpos ht (hs b (Multiset.mem_cons_self _ _)))
      (ih fun a ha => hs a (Multiset.mem_cons_of_mem ha))

private lemma im_sum_one_div_sub_neg {t : ℂ} (ht : 0 < t.im) (s : Multiset ℂ)
    (hs : ∀ a ∈ s, a.im ≤ 0) (hs0 : s ≠ 0) : ((s.map fun a ↦ 1 / (t - a)).sum).im < 0 := by
  obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero hs0
  obtain ⟨s', rfl⟩ := Multiset.exists_cons_of_mem hb
  rw [Multiset.map_cons, Multiset.sum_cons, Complex.add_im]
  exact add_neg_of_neg_of_nonpos (im_one_div_sub_neg ht (hs b (Multiset.mem_cons_self _ _)))
    (im_sum_one_div_sub_nonpos ht.le s' fun a ha => hs a (Multiset.mem_cons_of_mem ha))

/-- One step of the operator: `x p' - r p`. -/
private lemma eval_step_ne_zero {p : ℂ[X]} (hroots : ∀ z ∈ p.roots, z.im ≤ 0) {t x : ℂ} {r : ℝ}
    (ht : 0 ≤ t.im) (hpt : p.eval t ≠ 0) (hrx : r * x.im < 0) :
    x * (derivative p).eval t - r * p.eval t ≠ 0 := by
  intro h
  have hx : x ≠ 0 := by
    rintro rfl
    simp at hrx
  have hlog := (IsAlgClosed.splits p).eval_derivative_div_eval_of_ne_zero hpt
  have hq : (derivative p).eval t / p.eval t = r / x := by
    rw [div_eq_div_iff hpt hx]
    linear_combination h
  have him : ((r : ℂ) / x).im = -(r * x.im) / Complex.normSq x := by
    rw [div_eq_mul_inv, Complex.mul_im, Complex.inv_re, Complex.inv_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have hpos : 0 < ((r : ℂ) / x).im := by
    rw [him]
    exact div_pos (by linarith) (Complex.normSq_pos.mpr hx)
  have hnp := im_sum_one_div_sub_nonpos ht p.roots hroots
  rw [← hlog, hq] at hnp
  linarith

/-- The operator `p ↦ x p' - r p`. -/
private noncomputable def step (x : ℂ) (r : ℝ) (p : ℂ[X]) : ℂ[X] :=
  C x * derivative p - C (r : ℂ) * p

private lemma step_coeff (x : ℂ) (r : ℝ) (p : ℂ[X]) (j : ℕ) :
    (step x r p).coeff j = x * (p.coeff (j + 1) * (j + 1)) - r * p.coeff j := by
  simp [step, coeff_derivative]

private lemma step_ne_zero {p : ℂ[X]} (hp : p ≠ 0) {x : ℂ} {r : ℝ} (hrx : r * x.im < 0) :
    step x r p ≠ 0 := by
  have hr : (r : ℂ) ≠ 0 := by
    rintro h
    rw [Complex.ofReal_eq_zero] at h
    subst h
    simp at hrx
  intro h0
  have hc := congrArg (fun q : ℂ[X] => q.coeff p.natDegree) h0
  simp only [step_coeff, coeff_zero] at hc
  rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), zero_mul, mul_zero, zero_sub,
    neg_eq_zero] at hc
  exact mul_ne_zero hr (leadingCoeff_ne_zero.mpr hp) hc

private lemma step_roots {p : ℂ[X]} (hp : p ≠ 0) (hroots : ∀ z ∈ p.roots, z.im ≤ 0) {x : ℂ}
    {r : ℝ} (hrx : r * x.im < 0) : ∀ z ∈ (step x r p).roots, z.im ≤ 0 := by
  intro z hz
  by_contra hlt
  rw [not_le] at hlt
  have hpz : p.eval z ≠ 0 := fun h0 =>
    (not_lt.mpr (hroots z ((mem_roots hp).mpr h0))) hlt
  have hz0 := (mem_roots (step_ne_zero hp hrx)).mp hz
  rw [IsRoot.def] at hz0
  simp only [step, eval_sub, eval_mul, eval_C] at hz0
  exact eval_step_ne_zero hroots hlt.le hpz hrx hz0

private lemma step_natTrailingDegree {p : ℂ[X]} (hp : p ≠ 0) (hroots : ∀ z ∈ p.roots, z.im ≤ 0)
    {x : ℂ} {r : ℝ} (hrx : r * x.im < 0) :
    (step x r p).natTrailingDegree = p.natTrailingDegree - 1 := by
  have hx : x ≠ 0 := by
    rintro rfl
    simp at hrx
  have htc : p.coeff p.natTrailingDegree ≠ 0 := by
    simpa [trailingCoeff] using (trailingCoeff_eq_zero (p := p)).not.mpr hp
  apply le_antisymm
  · apply natTrailingDegree_le_of_ne_zero
    rcases Nat.eq_zero_or_pos p.natTrailingDegree with h0 | hpos
    · rw [h0] at htc ⊢
      rw [coeff_zero_eq_eval_zero] at htc ⊢
      simp only [step, eval_sub, eval_mul, eval_C]
      exact eval_step_ne_zero hroots le_rfl htc hrx
    · have h1 : p.coeff (p.natTrailingDegree - 1) = 0 :=
        coeff_eq_zero_of_lt_natTrailingDegree (by omega)
      rw [step_coeff, h1, Nat.sub_add_cancel hpos, mul_zero, sub_zero]
      exact mul_ne_zero hx (mul_ne_zero htc (Nat.cast_add_one_ne_zero _))
  · apply le_natTrailingDegree (step_ne_zero hp hrx)
    intro m hm
    rw [step_coeff, coeff_eq_zero_of_lt_natTrailingDegree (by omega),
      coeff_eq_zero_of_lt_natTrailingDegree (by omega)]
    simp

/-- The derivative scaled by `x`, as a linear endomorphism of `ℂ[X]`. -/
private noncomputable def scaledDeriv (x : ℂ) : Module.End ℂ ℂ[X] := x • derivative

private lemma aeval_X_sub_C_apply (x : ℂ) (r : ℝ) (p : ℂ[X]) :
    aeval (scaledDeriv x) (X - C (r : ℂ)) p = step x r p := by
  simp [scaledDeriv, step, smul_eq_C_mul]

/-- The factors `x D - r` for `r` in a multiset with `r · Im x < 0` keep the zeros in the closed
lower half-plane and lower the order of vanishing at `0` by one each, stopping at `0`. -/
private lemma aeval_prod_apply (x : ℂ) (s : Multiset ℝ) (hs : ∀ r ∈ s, r * x.im < 0) {G : ℂ[X]}
    (hG : G ≠ 0) (hroots : ∀ z ∈ G.roots, z.im ≤ 0) :
    aeval (scaledDeriv x) ((s.map fun r : ℝ ↦ X - C (r : ℂ)).prod) G ≠ 0 ∧
      (∀ z ∈ (aeval (scaledDeriv x) ((s.map fun r : ℝ ↦ X - C (r : ℂ)).prod) G).roots,
        z.im ≤ 0) ∧
      (aeval (scaledDeriv x) ((s.map fun r : ℝ ↦ X - C (r : ℂ)).prod) G).natTrailingDegree =
        G.natTrailingDegree - Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, map_one, one_apply_eq_self,
      Multiset.card_zero, Nat.sub_zero]
    exact ⟨hG, hroots, by simp⟩
  | cons r s ih =>
    obtain ⟨h1, h2, h3⟩ := ih fun r' hr' => hs r' (Multiset.mem_cons_of_mem hr')
    have hr := hs r (Multiset.mem_cons_self _ _)
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul, mul_apply_eq_comp,
      aeval_X_sub_C_apply]
    refine ⟨step_ne_zero h1 hr, step_roots h1 h2 hr, ?_⟩
    rw [step_natTrailingDegree h1 h2 hr, h3, Multiset.card_cons, Nat.sub_sub]

/-- The zeros of the derivative stay in the closed lower half-plane. -/
private lemma derivative_roots {p : ℂ[X]} (hroots : ∀ z ∈ p.roots, z.im ≤ 0) :
    ∀ z ∈ (derivative p).roots, z.im ≤ 0 := by
  intro z hz
  by_contra hlt
  rw [not_le] at hlt
  have hd : derivative p ≠ 0 := ne_zero_of_mem_roots hz
  have hp : p ≠ 0 := fun h => hd (by simp [h])
  have hpz : p.eval z ≠ 0 := fun h0 =>
    (not_lt.mpr (hroots z ((mem_roots hp).mpr h0))) hlt
  have hdz : (derivative p).eval z = 0 := (mem_roots hd).mp hz
  have hlog := (IsAlgClosed.splits p).eval_derivative_div_eval_of_ne_zero hpz
  rw [hdz, zero_div] at hlog
  have hr0 : p.roots ≠ 0 := by
    intro h0
    have hdeg : p.natDegree = 0 := by
      rw [← IsAlgClosed.card_roots_eq_natDegree, h0, Multiset.card_zero]
    exact hd (derivative_of_natDegree_zero hdeg)
  have hneg := im_sum_one_div_sub_neg hlt p.roots hroots hr0
  rw [← hlog, Complex.zero_im] at hneg
  exact lt_irrefl _ hneg

private lemma iterate_derivative_roots {p : ℂ[X]} (hroots : ∀ z ∈ p.roots, z.im ≤ 0) (e : ℕ) :
    ∀ z ∈ (derivative^[e] p).roots, z.im ≤ 0 := by
  induction e with
  | zero => simpa using hroots
  | succ e ih =>
    rw [Function.iterate_succ_apply']
    exact derivative_roots ih

/-- `g(x D) F` at `0` is `∑ k! cₖ aₖ xᵏ`. -/
private lemma eval_zero_aeval_scaledDeriv (x : ℂ) (g F : ℂ[X]) :
    (aeval (scaledDeriv x) g F).eval 0 =
      ∑ k ∈ Finset.range (g.natDegree + 1),
        g.coeff k * x ^ k * ((k.factorial : ℂ) * F.coeff k) := by
  rw [aeval_eq_sum_range, LinearMap.sum_apply, eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [LinearMap.smul_apply, scaledDeriv, smul_pow, LinearMap.smul_apply,
    pow_apply_eq_iterate, eval_smul, eval_smul, ← coeff_zero_eq_eval_zero,
    coeff_iterate_derivative, zero_add, Nat.descFactorial_self, nsmul_eq_mul, smul_eq_mul,
    smul_eq_mul]
  ring

/-- A real polynomial without zeros in one of the two open half-planes splits over `ℝ`. -/
private lemma splits_of_aeval_ne_zero {h : ℝ[X]}
    (hne : (∀ z : ℂ, 0 < z.im → aeval z h ≠ 0) ∨ (∀ z : ℂ, z.im < 0 → aeval z h ≠ 0)) :
    h.Splits := by
  apply Splits.of_splits_algebraMap (A := ℂ) (IsAlgClosed.splits _)
  intro a ha
  rw [mem_rootSet] at ha
  have hconj : aeval ((starRingEnd ℂ) a) h = 0 := by
    rw [Polynomial.aeval_conj, ha.2, map_zero]
  have hconj_im : ((starRingEnd ℂ) a).im = -a.im := Complex.conj_im a
  have him : a.im = 0 := by
    by_contra hne0
    rcases hne with hup | hlow
    · rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · exact hup _ (by rw [hconj_im]; linarith) hconj
      · exact hup a hgt ha.2
    · rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · exact hlow a hlt ha.2
      · exact hlow _ (by rw [hconj_im]; linarith) hconj
  exact ⟨a.re, Complex.ext (by simp) (by simp [him])⟩

/-- **Schur's composition theorem for real-rooted polynomials.** Let $f = \sum_k a_k x^k$ and
$g = \sum_k c_k x^k$ be real polynomials that split over $\mathbb{R}$, and suppose that the zeros
of $g$ are either all $\le 0$ or all $\ge 0$. Let $d = \min(\deg f, \deg g)$, where the zero
polynomial is given degree $0$. Then the polynomial $\sum_{k=0}^{d} k!\, a_k c_k x^k$ also splits
over $\mathbb{R}$.

The paper asks that the zeros of one of the two polynomials lie on the same side of the origin;
by symmetry this is taken to be $g$, and zeros at $0$ are allowed.

Source: Moussa Benoumhani, *The Distribution of the Number of Fixed Points in k-Permutations*,
INTEGERS 24 (2024), Article A54, Theorem 2 (Schur) (`integers-2024-A54-thm-2`). -/
public theorem schur_factorial_hadamard_real_roots {f g : ℝ[X]}
    (hf : f.Splits) (hg : g.Splits)
    (hsign : (∀ x ∈ g.roots, x ≤ 0) ∨ (∀ x ∈ g.roots, 0 ≤ x)) :
    let h : ℝ[X] := ∑ k ∈ Finset.range (min f.natDegree g.natDegree + 1),
      C ((k.factorial : ℝ) * f.coeff k * g.coeff k) * X ^ k
    h.Splits := by
  intro h
  classical
  have hcoeff : ∀ k, h.coeff k = k.factorial * f.coeff k * g.coeff k := by
    intro k
    simp only [h, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with hk
    · rfl
    · rcases le_total f.natDegree g.natDegree with hfg | hfg
      · rw [min_eq_left hfg] at hk
        rw [coeff_eq_zero_of_natDegree_lt (by omega)]
        ring
      · rw [min_eq_right hfg] at hk
        rw [coeff_eq_zero_of_natDegree_lt (p := g) (by omega)]
        ring
  -- the case where every product `aₖ cₖ` vanishes
  have hzero : (∀ k, f.coeff k * g.coeff k = 0) → h.Splits := by
    intro hk
    have : h = 0 := by
      ext k
      rw [hcoeff, coeff_zero, mul_assoc, hk, mul_zero]
    rw [this]
    exact Splits.zero
  by_cases hg0 : g = 0
  · exact hzero fun k => by simp [hg0]
  -- factor `g = c (∏ (X - r)) Xᵉ`, the `r` the nonzero roots
  set e := g.roots.count 0 with he
  set N := g.roots.filter (· ≠ 0) with hN
  have hroots_split : g.roots = Multiset.replicate e 0 + N := by
    rw [he, hN, ← Multiset.filter_eq', Multiset.filter_add_not]
  have hgfac : g = C g.leadingCoeff * ((N.map fun r : ℝ ↦ X - C r).prod * X ^ e) := by
    conv_lhs => rw [hg.eq_prod_roots, hroots_split]
    rw [Multiset.map_add, Multiset.prod_add, Multiset.map_replicate, Multiset.prod_replicate,
      C_0, sub_zero]
    ring
  have hdeg : g.natDegree = e + Multiset.card N := by
    rw [hg.natDegree_eq_card_roots, hroots_split, Multiset.card_add, Multiset.card_replicate]
  set F : ℂ[X] := f.map (algebraMap ℝ ℂ) with hF
  set G : ℂ[X] := derivative^[e] F with hG
  have hGcoeff : ∀ k, e ≤ k → G.coeff (k - e) = (k.descFactorial e : ℂ) * f.coeff k := by
    intro k hk
    rw [hG, coeff_iterate_derivative, Nat.sub_add_cancel hk, nsmul_eq_mul, hF, coeff_map]
    rfl
  by_cases hgood : G ≠ 0 ∧ G.natTrailingDegree ≤ Multiset.card N
  swap
  · -- all products `aₖ cₖ` vanish
    apply hzero
    intro k
    by_cases hck : g.coeff k = 0
    · rw [hck, mul_zero]
    have hek : e ≤ k := by
      by_contra hlt
      apply hck
      rw [hgfac, coeff_C_mul, coeff_mul_X_pow']
      simp [hlt]
    have hkN : k - e ≤ Multiset.card N := by
      have := le_natDegree_of_ne_zero hck
      omega
    have hGk : G.coeff (k - e) = 0 := by
      rcases not_and_or.mp hgood with hG0 | hlt
      · rw [not_not.mp hG0, coeff_zero]
      · exact coeff_eq_zero_of_lt_natTrailingDegree (by omega)
    rw [hGcoeff k hek] at hGk
    have hdf : (k.descFactorial e : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.descFactorial_eq_zero_iff_lt.not.mpr (by omega))
    have hfk : (f.coeff k : ℂ) = 0 := (mul_eq_zero.mp hGk).resolve_left hdf
    rw [Complex.ofReal_eq_zero.mp hfk, zero_mul]
  obtain ⟨hGne, hGtrail⟩ := hgood
  -- the zeros of `F`, hence of `G`, are real
  have hFroots : ∀ z ∈ F.roots, z.im ≤ 0 := by
    intro z hz
    rw [hF, hf.roots_map] at hz
    obtain ⟨r, -, rfl⟩ := Multiset.mem_map.mp hz
    simp
  have hGroots := iterate_derivative_roots hFroots e
  -- on a suitable open half-plane `aeval z h ≠ 0`
  have hmain : ∀ z : ℂ, z ≠ 0 → (∀ r ∈ N, r * z.im < 0) → aeval z h ≠ 0 := by
    intro z hz hrz
    have hhdeg : h.natDegree < g.natDegree + 1 := by
      rw [Nat.lt_succ_iff, natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [hcoeff, coeff_eq_zero_of_natDegree_lt hk, mul_zero]
    have hval : aeval z h = (aeval (scaledDeriv z) (g.map (algebraMap ℝ ℂ)) F).eval 0 := by
      rw [eval_zero_aeval_scaledDeriv, aeval_eq_sum_range' hhdeg,
        natDegree_map]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hcoeff, coeff_map, hF, coeff_map, Complex.real_smul]
      simp only [Complex.coe_algebraMap]
      push_cast
      ring
    have hgmap : g.map (algebraMap ℝ ℂ) = C (g.leadingCoeff : ℂ) *
        ((N.map fun r : ℝ ↦ X - C (r : ℂ)).prod * X ^ e) := by
      conv_lhs => rw [hgfac]
      simp [Polynomial.map_multiset_prod, Multiset.map_map]
    obtain ⟨hQ0, -, hQtrail⟩ := aeval_prod_apply z N hrz hGne hGroots
    have hQ : (aeval (scaledDeriv z) ((N.map fun r : ℝ ↦ X - C (r : ℂ)).prod) G).eval 0 ≠ 0 := by
      have h0 : (aeval (scaledDeriv z)
          ((N.map fun r : ℝ ↦ X - C (r : ℂ)).prod) G).natTrailingDegree = 0 := by
        rw [hQtrail]
        omega
      rw [natTrailingDegree_eq_zero] at h0
      rw [← coeff_zero_eq_eval_zero]
      exact h0.resolve_left hQ0
    have hpow : (scaledDeriv z ^ e) F = z ^ e • G := by
      rw [scaledDeriv, smul_pow, LinearMap.smul_apply, pow_apply_eq_iterate]
    have hlc : (g.leadingCoeff : ℂ) ≠ 0 := by
      exact_mod_cast leadingCoeff_ne_zero.mpr hg0
    rw [hval, hgmap, map_mul, aeval_C, map_mul, aeval_X_pow, mul_apply_eq_comp,
      mul_apply_eq_comp, hpow, map_smul, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
      one_apply_eq_self, eval_smul, eval_smul, smul_eq_mul, smul_eq_mul]
    exact mul_ne_zero hlc (mul_ne_zero (pow_ne_zero _ hz) hQ)
  apply splits_of_aeval_ne_zero
  rcases hsign with hle | hge
  · left
    intro z hz
    refine hmain z (fun h0 => by simp [h0] at hz) fun r hr => ?_
    have hr' := Multiset.mem_filter.mp hr
    have : r < 0 := lt_of_le_of_ne (hle r hr'.1) hr'.2
    nlinarith
  · right
    intro z hz
    refine hmain z (fun h0 => by simp [h0] at hz) fun r hr => ?_
    have hr' := Multiset.mem_filter.mp hr
    have : 0 < r := lt_of_le_of_ne (hge r hr'.1) (Ne.symm hr'.2)
    nlinarith

end MetaMathlibExt

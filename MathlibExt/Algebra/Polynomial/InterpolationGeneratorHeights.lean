/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Complementary heights of homogeneous interpolation generators

One complex linear constraint at each of several distinct nodes defines a module of
polynomial pairs. A basis adapted to the height filtration gives unique coordinates,
including sharp bounds on the degrees of those coordinates.
-/

open Finset

namespace Polynomial.PairInterpolation

private abbrev R := Polynomial ℂ

private abbrev V := R × R

/-- **Height counts the leading position as well as the leading polynomial degree.**

The height of $(p,q)$ is $\max(2\deg p,2\deg q+1)$, with $\deg 0=-\infty$.
In particular the zero pair has height $-\infty$; a nonzero first (second) leading
coordinate gives even (odd) height.

Source: L. Golinskii and M. Kudryavtsev, *Rational interpolation and mixed inverse spectral
problem for finite CMV matrices*, Journal of Approximation Theory 159 (2009), no. 1, 61–84,
[DOI](https://doi.org/10.1016/j.jat.2008.09.003), read in
[arXiv:0709.2214v1](https://arxiv.org/pdf/0709.2214v1#page=4), Definition 2.1, (2.5)–(2.7),
p. 4. -/
@[expose] public noncomputable def height (v : ℂ[X] × ℂ[X]) : WithBot ℕ :=
  max (v.1.degree + v.1.degree) (v.2.degree + v.2.degree + 1)

private lemma hzero : height 0 = ⊥ := by simp [height]

private lemma hs (a : R) (v : V) : height (a • v) = (a.degree + a.degree) + height v := by
  simp only [height, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, degree_mul, add_max]
  congr 1 <;> ac_rfl

private lemma hneg (v : V) : height (-v) = height v := by simp [height]

private lemma hle (v w : V) : height (v + w) ≤ max (height v) (height w) := by
  dsimp only [height, Prod.fst_add, Prod.snd_add]; apply max_le
  · calc (v.1 + w.1).degree + (v.1 + w.1).degree ≤
          max v.1.degree w.1.degree + max v.1.degree w.1.degree :=
            add_le_add (degree_add_le ..) (degree_add_le ..)
         _ ≤ _ := by rcases le_total v.1.degree w.1.degree with h | h
                     · rw [max_eq_right h]; exact (le_max_left ..).trans (le_max_right ..)
                     · rw [max_eq_left h]; exact (le_max_left ..).trans (le_max_left ..)
  · calc (v.2 + w.2).degree + (v.2 + w.2).degree + 1 ≤
          max v.2.degree w.2.degree + max v.2.degree w.2.degree + 1 :=
            add_le_add (add_le_add (degree_add_le ..) (degree_add_le ..)) le_rfl
         _ ≤ _ := by rcases le_total v.2.degree w.2.degree with h | h
                     · rw [max_eq_right h]; exact (le_max_right ..).trans (le_max_right ..)
                     · rw [max_eq_left h]; exact (le_max_right ..).trans (le_max_left ..)

private lemma hadd {v w : V} (h : height v ≠ height w) :
    height (v + w) = max (height v) (height w) := by
  have one (v w : V) (lt : height w < height v) : height v ≤ height (v + w) := by
    have e := hle (v + w) (-w); rw [add_neg_cancel_right, hneg] at e
    exact (le_max_iff.mp e).resolve_right lt.not_ge
  apply le_antisymm (hle ..); rcases lt_or_gt_of_ne h with lt | lt
  · rw [max_eq_right lt.le, add_comm]; exact one _ _ lt
  · rw [max_eq_left lt.le]; exact one _ _ lt

private lemma coeff_height (a : R) (v : V) (k : ℕ) (ha : a ≠ 0) (hv : height v = k) :
    height (a • v) = ↑(2 * a.natDegree + k) := by
  rw [hs, hv, degree_eq_natDegree ha]; norm_cast; omega

private abbrev disc (z a b : ℂ) (v : V) := a * v.1.eval z + b * v.2.eval z

private lemma ds (z a b : ℂ) (f : R) (v : V) : disc z a b (f • v) = f.eval z * disc z a b v := by
  simp [disc, smul_eq_mul]; ring

private lemma da (z a b : ℂ) (v w : V) : disc z a b (v + w) = disc z a b v + disc z a b w := by
  simp [disc]; ring

variable {n : ℕ}

private def fits (z a b : Fin n → ℂ) (t : Finset (Fin n)) (v : V) :=
  ∀ j ∈ t, disc (z j) (a j) (b j) v = 0

/-- **Polynomial pairs satisfying homogeneous interpolation conditions form a module.**

At nodes $z_j$ the equations are $a_jp(z_j)+b_jq(z_j)=0$. Both entries may vanish
at a node: this is a module of pairs, not a collection of everywhere-defined quotients.

Source: L. Golinskii and M. Kudryavtsev, *Rational interpolation and mixed inverse spectral
problem for finite CMV matrices*, Journal of Approximation Theory 159 (2009), no. 1, 61–84,
[DOI](https://doi.org/10.1016/j.jat.2008.09.003), read in
[arXiv:0709.2214v1](https://arxiv.org/pdf/0709.2214v1#page=3), (2.3) and the discussion
on p. 3. The module is defined here without requiring distinct nodes or nonzero rows. -/
@[expose] public noncomputable def solutions (z a b : Fin n → ℂ) :
    Submodule ℂ[X] (ℂ[X] × ℂ[X]) where
  carrier := {v | ∀ j, a j * v.1.eval (z j) + b j * v.2.eval (z j) = 0}
  zero_mem' := by simp
  add_mem' := fun {v w} hv hw j ↦ by
    change disc (z j) (a j) (b j) (v + w) = 0; rw [da]; simp only [disc, hv j, hw j, add_zero]
  smul_mem' := fun c v hv j ↦ by
    change disc (z j) (a j) (b j) (c • v) = 0; rw [ds]; simp only [disc, hv j, mul_zero]

private lemma onto (z a b : Fin n → ℂ) (hz : Function.Injective z)
    (hn : ∀ j, a j ≠ 0 ∨ b j ≠ 0) (y : Fin n → ℂ) :
    ∃ v : V, ∀ j, disc (z j) (a j) (b j) v = y j := by
  classical
  let p := fun j ↦ if a j = 0 then 0 else y j / a j
  let q := fun j ↦ if a j = 0 then y j / b j else 0
  refine ⟨⟨Lagrange.interpolate univ z p, Lagrange.interpolate univ z q⟩, ?_⟩; intro j
  simp only [disc, Lagrange.eval_interpolate_at_node _ hz.injOn (mem_univ j)]
  by_cases h : a j = 0
  · have hb := (hn j).resolve_left (not_not.mpr h); simp [p, q, h]; field_simp
  · simp [p, q, h]; field_simp

private lemma codim (z a b : Fin n → ℂ) (hz : Function.Injective z) (hn : ∀ j, a j ≠ 0 ∨ b j ≠ 0) :
    Module.finrank ℂ (V ⧸ (solutions z a b).restrictScalars ℂ) = n := by
  let D : V →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun v j ↦ disc (z j) (a j) (b j) v
      map_add' := fun v w ↦ _root_.funext (fun j ↦ da (z j) (a j) (b j) v w)
      map_smul' := fun c v ↦ by ext j; simp [disc, Algebra.smul_def]; ring }
  have eq : D.ker = (solutions z a b).restrictScalars ℂ := by
    ext v; exact ⟨fun h j ↦ congrFun h j, fun h ↦ _root_.funext h⟩
  have surj : Function.Surjective D := fun y ↦ by
    obtain ⟨v, h⟩ := onto z a b hz hn y; exact ⟨v, _root_.funext h⟩
  rw [← eq, (D.quotKerEquivOfSurjective surj).finrank_eq]; simp

private abbrev gen (z a b : Fin n → ℂ) (t : Finset (Fin n)) (r s : V) :=
  ∀ v, fits z a b t v ↔ ∃ A B : R, v = A • r + B • s

private lemma swap {z a b : Fin n → ℂ} {t r s} (hg : gen z a b t r s) : gen z a b t s r := by
  intro v; rw [hg]; constructor <;> rintro ⟨A, B, h⟩ <;> exact ⟨B, A, h.trans (add_comm ..)⟩

private lemma pivot {z a b : Fin n → ℂ} {t i r s k l} (hg : gen z a b t r s)
    (hr : height r = (k : ℕ)) (hs' : height s = (l : ℕ)) (dr : disc (z i) (a i) (b i) r ≠ 0)
    (ord : k < l ∨ disc (z i) (a i) (b i) s = 0) :
    ∃ r' s', gen z a b (insert i t) r' s' ∧ height r' = ↑(k + 2) ∧ height s' = ↑l := by
  let D := disc (z i) (a i) (b i); let c := D s / D r; let g : R := X - C (z i)
  let s' := s - C c • r
  have cs : c * D r = D s := div_mul_cancel₀ _ dr
  have dt : D s' = 0 := by
    change disc _ _ _ (s - C c • r) = 0
    simp only [sub_eq_add_neg, da, ← neg_smul, ds, eval_neg, eval_C]
    linear_combination -cs
  refine ⟨g • r, s', ?_, ?_, ?_⟩
  · intro v; constructor
    · intro hv
      obtain ⟨A, B, e⟩ := (hg v).mp (fun j hj ↦ hv j (mem_insert_of_mem hj))
      have val := hv i (mem_insert_self i t); rw [e, da, ds, ds] at val
      have root : (A + B * C c).eval (z i) = 0 := by
        apply (mul_right_cancel₀ dr); rw [zero_mul, eval_add, eval_mul, eval_C]
        change (_ + _) * D r = 0
        linear_combination val + B.eval (z i) * cs
      obtain ⟨p, hp⟩ := (dvd_iff_isRoot.mpr root : g ∣ A + B * C c)
      exact ⟨p, B, by rw [e]; dsimp only [s']; rw [← mul_smul, mul_comm p g, ← hp]; module⟩
    · rintro ⟨A, B, rfl⟩; intro j hj; rcases mem_insert.mp hj with rfl | ht
      · change D (A • (g • r) + B • s') = 0
        have dg : D (g • r) = 0 := by dsimp only [D]; rw [ds]; simp [g]
        calc _ = A.eval (z j) * D (g • r) + B.eval (z j) * D s' := by
               rw [show D _ = _ from da (z j) (a j) (b j) (A • (g • r)) (B • s'),
                 ds (z j) (a j) (b j) A (g • r), ds (z j) (a j) (b j) B s']
             _ = 0 := by rw [dg, dt]; ring
      · have old := (hg (A • (g • r) + B • s')).mpr ⟨A * g - B * C c, B, by dsimp only [s']; module⟩
        exact old j ht
  · rw [coeff_height g r k (X_sub_C_ne_zero _) hr]
    congr 1; rw [show g.natDegree = 1 from natDegree_X_sub_C _]; omega
  · by_cases c0 : c = 0
    · simp [s', c0, hs']
    have kl : k < l := ord.resolve_right fun e ↦ c0 (by simp [c, D, e])
    have small : height (-(C c • r)) < height s := by
      rw [hneg, coeff_height _ _ _ (C_ne_zero.mpr c0) hr, hs', natDegree_C]
      exact_mod_cast (by omega : 2 * 0 + k < l)
    rw [show s' = s+ -(C c • r) from sub_eq_add_neg .., hadd small.ne', max_eq_left small.le, hs']

private lemma reduced (z a b : Fin n → ℂ) (hz : Function.Injective z)
    (hn : ∀ j, a j ≠ 0 ∨ b j ≠ 0) (t : Finset (Fin n)) :
    ∃ (r s : V) (k l : ℕ), gen z a b t r s ∧ height r = k ∧ height s = l ∧
      k % 2 ≠ l % 2 ∧ k + l = 2 * t.card + 1 := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨(1, 0), (0, 1), 0, 1, ?_, by simp [height], by simp [height], by norm_num, by simp⟩
    intro v; constructor
    · intro _; exact ⟨v.1, v.2, by ext <;> simp [smul_eq_mul]⟩
    · intro _; simp [fits]
  | insert i t hi ih =>
    obtain ⟨r, s, k, l, hg, hr, hs', par, num⟩ := ih
    let D := disc (z i) (a i) (b i)
    -- Surjectivity supplies a pair fitting the old nodes with discrepancy one at the new one.
    have someD : D r ≠ 0 ∨ D s ≠ 0 := by
      by_contra! both
      obtain ⟨u, hu⟩ := onto z a b hz hn (Pi.single i 1)
      have fit : fits z a b t u := by
        intro j hj; rw [hu]; apply Pi.single_eq_of_ne
        intro e; subst j; exact hi hj
      obtain ⟨A, B, e⟩ := (hg u).mp fit
      have v := hu i; rw [e, da, ds (z i) (a i) (b i) A r, ds (z i) (a i) (b i) B s] at v
      change A.eval (z i) * D r + B.eval (z i) * D s = (Pi.single i 1 : Fin n → ℂ) i at v
      simp [both.1, both.2] at v
    -- Pivot on a nonzero discrepancy of least height.
    by_cases cond : D r ≠ 0 ∧ (k < l ∨ D s = 0)
    · obtain ⟨r', s', gg, e, f⟩ := pivot hg hr hs' cond.1 cond.2
      exact ⟨r', s', k + 2, l, gg, e, f, by omega, by rw [card_insert_of_notMem hi]; omega⟩
    · have dr : D s ≠ 0 := fun e ↦ cond ⟨someD.resolve_right (not_not.mpr e), Or.inr e⟩
      have ord : l < k ∨ D r = 0 := by
        by_cases h : D r = 0
        · exact Or.inr h
        · exact Or.inl (by by_contra! e; exact cond ⟨h, Or.inl (by omega)⟩)
      obtain ⟨s', r', gg, e, f⟩ := pivot (swap hg) hs' hr dr ord
      exact ⟨s', r', l + 2, k, gg, e, f, by omega, by rw [card_insert_of_notMem hi]; omega⟩

private lemma predict {r s : V} {k l : ℕ} (er : height r = k) (es : height s = l)
    (par : k % 2 ≠ l % 2) (A B : R) :
    height (A • r + B • s) = max (A.degree + A.degree + k) (B.degree + B.degree + l) := by
  by_cases a : A = 0
  · subst A; simp [hs, es]
  by_cases b : B = 0
  · subst B; simp [hs, er]
  have ne : height (A • r) ≠ height (B • s) := by
    rw [coeff_height A r k a er, coeff_height B s l b es]
    exact_mod_cast (by omega : 2 * A.natDegree + k ≠ 2 * B.natDegree + l)
  rw [hadd ne, hs, hs, er, es]

private lemma coordinates {r s : V} {k l : ℕ} (er : height r = k) (es : height s = l)
    (par : k % 2 ≠ l % 2) :
    Function.Injective (fun c : V ↦ c.1 • r + c.2 • s) := by
  have ker (A B : R) (eq : A • r + B • s = 0) : A = 0 ∧ B = 0 := by
    have h := predict er es par A B; rw [eq, hzero] at h
    constructor
    · by_contra ha
      have ll := (le_max_left (A.degree + A.degree + k) (B.degree + B.degree + l)).trans h.ge
      rw [degree_eq_natDegree ha] at ll; norm_cast at ll
    · by_contra hb
      have ll := (le_max_right (A.degree + A.degree + k) (B.degree + B.degree + l)).trans h.ge
      rw [degree_eq_natDegree hb] at ll; norm_cast at ll
  rintro ⟨A, B⟩ ⟨C, D⟩ e
  change A • r + B • s = C • r + D • s at e
  have zero : (A - C) • r + (B - D) • s = 0 := by
    rw [sub_smul, sub_smul]; abel_nf at e ⊢; linear_combination e
  obtain ⟨h, g⟩ := ker _ _ zero; exact Prod.ext (sub_eq_zero.mp h) (sub_eq_zero.mp g)

private lemma extremal {r s : V} {k l : ℕ} (er : height r = k) (es : height s = l)
    (kl : k < l) (par : k % 2 ≠ l % 2)
    (A B : R) : (A • r + B • s ≠ 0 → ↑k ≤ height (A • r + B • s)) ∧
      (B ≠ 0 → ↑l ≤ height (A • r + B • s)) := by
  have eq := predict er es par A B
  have right (b : B ≠ 0) : ↑l ≤ height (A • r + B • s) := by
    rw [eq]; apply le_trans _ (le_max_right ..); rw [degree_eq_natDegree b]
    exact_mod_cast (by omega : l ≤ B.natDegree + B.natDegree + l)
  refine ⟨fun nz ↦ ?_, right⟩
  by_cases b : B = 0
  · have a : A ≠ 0 := by intro a; simp [a, b] at nz
    rw [eq]; apply le_trans _ (le_max_left ..); rw [degree_eq_natDegree a]
    exact_mod_cast (by omega : k ≤ A.natDegree + A.natDegree + k)
  · exact le_trans (by exact_mod_cast kl.le) (right b)


private abbrev multiple (r v : V) := ∃ A : R, v = A • r

private abbrev low (K : Submodule R V) (r : V) :=
  r ∈ K ∧ r ≠ 0 ∧ ∀ v ∈ K, v ≠ 0 → height r ≤ height v

private abbrev nextGen (K : Submodule R V) (r s : V) :=
  s ∈ K ∧ ¬multiple r s ∧ ∀ v ∈ K, ¬multiple r v → height s ≤ height v

private lemma lowBasis {K : Submodule R V} {r s : V} {k l : ℕ}
    (gen : ∀ v, v ∈ K ↔ ∃ A B : R, v = A • r + B • s) (er : height r = k) (es : height s = l)
    (kl : k < l) (par : k % 2 ≠ l % 2) : low K r ∧ nextGen K r s := by
  have ic := coordinates er es par
  have rK : r ∈ K := (gen _).mpr ⟨1, 0, by simp⟩
  have sK : s ∈ K := (gen _).mpr ⟨0, 1, by simp⟩
  have rn : r ≠ 0 := by intro e; rw [e, hzero] at er; exact WithBot.bot_ne_coe er
  have notS : ¬multiple r s := by
    rintro ⟨A, e⟩; have := ic (a₁ := ((0, 1) : V)) (a₂ := ((A, 0) : V)) (by simpa using e)
    simpa using congrArg Prod.snd this
  refine ⟨⟨rK, rn, ?_⟩, ⟨sK, notS, ?_⟩⟩
  · intro v hv nz; obtain ⟨A, B, rfl⟩ := (gen _).mp hv; rw [er]
    exact (extremal er es kl par A B).1 nz
  · intro v hv notM; obtain ⟨A, B, rfl⟩ := (gen _).mp hv; rw [es]
    apply (extremal er es kl par A B).2
    rintro rfl; exact notM ⟨A, by simp⟩

private lemma replaceBasis {K : Submodule R V} {r s r' s' : V} {k l : ℕ}
    (gen : ∀ v, v ∈ K ↔ ∃ A B : R, v = A • r + B • s) (er : height r = k) (es : height s = l)
    (kl : k < l) (par : k % 2 ≠ l % 2) (hr' : low K r') (hs' : nextGen K r' s') :
    height r' = ↑k ∧ height s' = ↑l ∧ ∀ v, v ∈ K ↔ ∃ A B : R, v = A • r' + B • s' := by
  obtain ⟨hr, hs⟩ := lowBasis gen er es kl par
  have e1 : height r' = k := (le_antisymm (hr'.2.2 _ hr.1 hr.2.1) (hr.2.2 _ hr'.1 hr'.2.1)).trans er
  obtain ⟨A, B, e⟩ := (gen _).mp hr'.1
  have bz : B = 0 := by
    by_contra b; have h := (extremal er es kl par A B).2 b; rw [← e, e1] at h
    exact kl.not_ge (WithBot.coe_le_coe.mp h)
  rw [bz, zero_smul, add_zero] at e
  have an : A ≠ 0 := fun a ↦ hr'.2.1 (by simp [e, a])
  have degA := coeff_height A r k an er; rw [← e, e1] at degA
  have degA0 : k = 2 * A.natDegree + k := by exact_mod_cast degA
  have ac := eq_C_of_natDegree_eq_zero (show A.natDegree = 0 by omega)
  let c := A.coeff 0
  have cn : c ≠ 0 := fun h ↦ an (ac.trans (by change C c = 0; rw [h, map_zero]))
  have convertR : r' = C c • r := e.trans (congrArg (fun f : R ↦ f • r) ac)
  have back : (C c⁻¹ : R) • r' = r := by
    rw [convertR, smul_smul, ← map_mul, inv_mul_cancel₀ cn, map_one, one_smul]
  have same (v) : multiple r' v ↔ multiple r v := by
    constructor
    · rintro ⟨f, rfl⟩; exact ⟨_, by rw [convertR, smul_smul]⟩
    · rintro ⟨f, rfl⟩; exact ⟨f * C c⁻¹, by rw [mul_smul, back]⟩
  -- All minimal choices span the same cyclic submodule, so their second heights agree.
  have e2 : height s' = l := (le_antisymm (hs'.2.2 _ hs.1 (fun h ↦ hs.2.1 ((same _).mp h)))
    (hs.2.2 _ hs'.1 (fun h ↦ hs'.2.1 ((same _).mpr h)))).trans es
  obtain ⟨T, U, f⟩ := (gen _).mp hs'.1
  have un : U ≠ 0 := fun h ↦ hs'.2.1 ((same _).mpr ⟨T, by simpa [h] using f⟩)
  have degU := (le_max_right (T.degree + T.degree + k) (U.degree + U.degree + l)).trans
    (predict er es par T U).ge
  rw [← f, e2, degree_eq_natDegree un] at degU
  have uc := eq_C_of_natDegree_eq_zero (show U.natDegree = 0 by norm_cast at degU; omega)
  let d := U.coeff 0
  have dn : d ≠ 0 := fun h ↦ un (uc.trans (by change C d = 0; rw [h, map_zero]))
  have solveS : (C d⁻¹ : R) • (s' - T • r) = s := by
    rw [f, add_sub_cancel_left, smul_smul, uc, ← map_mul, inv_mul_cancel₀ dn, map_one, one_smul]
  refine ⟨e1, e2, fun v ↦ ⟨?_, ?_⟩⟩
  · intro hv; obtain ⟨E, F, rfl⟩ := (gen _).mp hv
    refine ⟨(E - F * C d⁻¹ * T) * C c⁻¹, F * C d⁻¹, ?_⟩
    calc E • r + F • s = E • r + F • (C d⁻¹ • (s' - T • r)) := by rw [solveS]
         _ = _ := by rw [mul_smul _ (C c⁻¹), back]; module
  · rintro ⟨E, F, rfl⟩; exact K.add_mem (K.smul_mem _ hr'.1) (K.smul_mem _ hs'.1)

/-- **Two generators of complementary heights describe all homogeneous interpolants.**

At $n$ distinct complex nodes impose one nonzero homogeneous linear constraint on
the values of a polynomial pair. Let $K$ be the resulting solution module. For a polynomial
pair $v=(p,q)$, put $H(v)=\max(2\deg p,2\deg q+1)$, with $\deg 0=-\infty$. A minimal
generator $r$ is a nonzero solution of least height. A second generator $s$ has the
least height among solutions that are not polynomial multiples of $r$. Such a pair exists.

For every such choice, the heights $k=H(r)$ and $l=H(s)$ satisfy $k<l$ and $k+l=2n+1$.
Every solution has exactly one expression $Ar+Bs$ with $A,B$ polynomials, and

$$H(Ar+Bs)=\max(2\deg A+k,\;2\deg B+l).$$

Thus $K$ is free of rank two over $\mathbb C[X]$, whereas its codimension inside the
space of polynomial pairs, as a complex vector space, is $n$.

Source: L. Golinskii and M. Kudryavtsev, *Rational interpolation and mixed inverse spectral
problem for finite CMV matrices*, Journal of Approximation Theory 159 (2009), no. 1, 61–84,
[DOI](https://doi.org/10.1016/j.jat.2008.09.003), read in
[arXiv:0709.2214v1](https://arxiv.org/pdf/0709.2214v1#page=9), (2.3), p. 3, Definition 2.1
(2.5)–(2.7), p. 4, and Definition 2.6 and Proposition 2.7, p. 7 (minimal generators and
uniqueness up to a nonzero constant). Definition 2.9 and Theorems 2.10–2.11, pp. 9–11,
give the second generator, the complementary heights and representation (2.22); see its proof
on p. 12. Proposition 2.2, p. 4, states the unequal-height formula for arbitrary scalar
multipliers, but it fails if the higher term has multiplier zero. Here the heights are
compared after multiplication, with zero multipliers handled separately. The explicit
codimension statement and empty-node case are derived here. -/
public theorem complementary_generator_heights {n : ℕ} (z a b : Fin n → ℂ)
    (hz : Function.Injective z) (hn : ∀ j, a j ≠ 0 ∨ b j ≠ 0) :
    let K := solutions z a b
    let multiple := fun r v : ℂ[X] × ℂ[X] ↦ ∃ A : ℂ[X], v = A • r
    let minimal := fun r ↦ r ∈ K ∧ r ≠ 0 ∧ ∀ v ∈ K, v ≠ 0 → height r ≤ height v
    let second := fun r s ↦ s ∈ K ∧ ¬multiple r s ∧ ∀ v ∈ K, ¬multiple r v → height s ≤ height v
    Module.finrank ℂ ((ℂ[X] × ℂ[X]) ⧸ K.restrictScalars ℂ) = n ∧
      (∃ r s, minimal r ∧ second r s) ∧
      ∀ r s, minimal r → second r s → ∃ k l : ℕ, k < l ∧ k + l = 2 * n + 1 ∧
        height r = k ∧ height s = l ∧
        (∀ v, v ∈ K ↔ ∃! c : ℂ[X] × ℂ[X], v = c.1 • r + c.2 • s) ∧
        ∀ A B : ℂ[X], height (A • r + B • s) =
          max (A.degree + A.degree + k) (B.degree + B.degree + l) := by
  dsimp only
  obtain ⟨r, s, k, l, g, er, es, par, num⟩ := reduced z a b hz hn univ
  have fin : k + l = 2 * n + 1 := by simpa using num
  have sorted : ∃ (r s : V) (k l : ℕ), (∀ v, v ∈ solutions z a b ↔ ∃ A B : R, v = A • r + B • s) ∧
      height r = k ∧ height s = l ∧ k < l ∧ k % 2 ≠ l % 2 ∧ k + l = 2 * n + 1 := by
    have e (v) : v ∈ solutions z a b ↔ fits z a b univ v := by simp [solutions, fits]
    rcases lt_or_gt_of_ne (show k ≠ l by omega) with lt | lt
    · exact ⟨r, s, k, l, fun v ↦ (e v).trans (g v), er, es, lt, par, fin⟩
    · exact ⟨s, r, l, k, fun v ↦ (e v).trans ((swap g) v), es, er, lt, Ne.symm par, by omega⟩
  obtain ⟨v, w, h, j, gen, ev, ew, lt, opp, sum⟩ := sorted
  refine ⟨codim z a b hz hn, ⟨v, w, lowBasis gen ev ew lt opp⟩, ?_⟩
  intro y y' hy hy'
  obtain ⟨ey, ey', gg⟩ := replaceBasis gen ev ew lt opp hy hy'
  refine ⟨h, j, lt, sum, ey, ey', fun p ↦ ⟨?_, ?_⟩, predict ey ey' opp⟩
  · intro hp; obtain ⟨A, B, e⟩ := (gg p).mp hp
    exact ⟨(A, B), e, fun c hc ↦ coordinates ey ey' opp (hc.symm.trans e)⟩
  · rintro ⟨c, ec, _⟩; exact (gg p).mpr ⟨c.1, c.2, ec⟩

end Polynomial.PairInterpolation

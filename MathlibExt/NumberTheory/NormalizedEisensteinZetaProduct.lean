/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.NumberTheory.ModularForms.LevelOne.Basic
import Mathlib.Tactic

/-!
# The L-series of a normalized Eisenstein eigenform

## References

* J. S. Milne, *Modular Functions and Modular Forms*, §5, Lemma 5.25.
-/
open Complex Filter Topology Set UpperHalfPlane ArithmeticFunction EisensteinSeries
namespace ModularForm
private noncomputable abbrev sig (k n : ℕ) : ℂ :=
  ArithmeticFunction.sigma k n

private noncomputable abbrev pw (k n : ℕ) : ℂ :=
  (n : ℂ) ^ k

private lemma conv (k : ℕ) : LSeries.convolution (pw k) 1 = sig k := by
  funext n
  rw [LSeries.convolution_def]; change (∑ i ∈ n.divisorsAntidiagonal, pw k i.1 * 1) = _
  simp only [mul_one]; rw [Nat.sum_divisorsAntidiagonal (fun a _ => pw k a)]
  simp [sig, pw, ArithmeticFunction.sigma_apply]

private lemma shift (k : ℕ) (s : ℂ) : LSeries.term (pw k) s = LSeries.term 1 (s - k) := by
  funext n; by_cases hn : n = 0
  · simp [hn]
  · simp only [LSeries.term_of_ne_zero hn, pw, Pi.one_apply,
      Complex.cpow_sub _ _ (by exact_mod_cast hn : (n : ℂ) ≠ 0), Complex.cpow_natCast,
      one_div, inv_div]

private lemma sums (k : ℕ) {s : ℂ} (hs : (k : ℝ) + 1 < s.re) :
    LSeriesHasSum (sig k) s (riemannZeta s * riemannZeta (s - k)) := by
  have h1 : 1 < s.re := by have : 0 ≤ (k : ℝ) := Nat.cast_nonneg k; linarith
  have h2 : 1 < (s - k).re := by simp; linarith
  have h : LSeriesHasSum (pw k) s (riemannZeta (s - k)) := by
    change HasSum (LSeries.term (pw k) s) _; rw [shift]; exact LSeriesHasSum_one h2
  rw [← conv, mul_comm]; exact h.convolution (LSeriesHasSum_one h1)

private lemma converges (k : ℕ) (s : ℂ) :
    LSeriesSummable (sig k) s ↔ (k : ℝ) + 1 < s.re := by
  refine ⟨?_, fun h => (sums k h).LSeriesSummable⟩; intro h
  have le (n : ℕ) : ‖LSeries.term (pw k) s n‖ ≤ ‖LSeries.term (sig k) s n‖ := by
    by_cases hn : n = 0
    · simp [hn]
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, norm_div, norm_div]
    apply div_le_div_of_nonneg_right _ (norm_nonneg _)
    simp only [pw, sig, norm_pow, Complex.norm_natCast]
    exact_mod_cast
      (Finset.single_le_sum (f := fun i : ℕ => i ^ k) (fun i _ => Nat.zero_le _)
        (Nat.mem_divisors_self n hn))
  have small : Summable (LSeries.term (pw k) s) := Summable.of_norm_bounded h.norm le
  rw [shift] at small; have v := LSeriesSummable_one_iff.mp small
  simp only [sub_re, natCast_re] at v; linarith

private noncomputable abbrev Z (k : ℕ) (s : ℂ) :=
  riemannZeta s * riemannZeta (s - k)

private lemma bernNZ {w : ℕ} (hw : 4 ≤ w) (he : Even w) : (bernoulli w : ℂ) ≠ 0 := by
  obtain ⟨n, en⟩ := he; have wn : w = 2 * n := by omega
  have nn : n ≠ 0 := by omega
  have z :=
    riemannZeta_ne_zero_of_one_lt_re (s := (w : ℂ))
      (by rw [Complex.natCast_re]; exact_mod_cast (by omega : 1 < w))
  intro zero; rw [wn, Nat.cast_mul, Nat.cast_two, riemannZeta_two_mul_nat nn] at z
  rw [wn] at zero; simp [zero] at z

private lemma shiftOne (k : ℕ) (w : ℂ) (e : w = k + 1) :
    Tendsto (fun s : ℂ => s - k) (𝓝[≠] w) (𝓝[≠] 1) := by
  apply tendsto_nhdsWithin_iff.mpr; constructor
  · have h : ContinuousAt (fun s : ℂ => s - k) w := by fun_prop
    simpa [e] using h.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin (a := w) (s := { w }ᶜ)] with x hx; intro eq
    apply hx; change x = w; rw [e]; change x - k = 1 at eq; linear_combination eq

private lemma res (k : ℕ) {w : ℂ} (e : w = k + 1) (ne : w ≠ 1) :
    Tendsto (fun s : ℂ => (s - w) * Z k s) (𝓝[≠] w) (𝓝 (riemannZeta w)) := by
  have v : Tendsto riemannZeta (𝓝[≠] w) (𝓝 (riemannZeta w)) :=
    (differentiableAt_riemannZeta ne).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have u := riemannZeta_residue_one.comp (shiftOne k w e); rw [← mul_one (riemannZeta w)]
  apply (v.mul u).congr'; apply Eventually.of_forall; intro x; dsimp [Z]; rw [e]; ring

private lemma cancel {k : ℕ} (zero : riemannZeta (1 - k) = 0) (ne : (1 : ℂ) - k ≠ 1) :
    Tendsto (Z k) (𝓝[≠] 1) (𝓝 (deriv riemannZeta (1 - k))) := by
  have h :=
    (differentiableAt_riemannZeta ne).hasDerivAt.comp 1
      ((hasDerivAt_id (1 : ℂ)).sub_const (k : ℂ))
  simp only [mul_one] at h; have t := h.tendsto_slope
  have eq := riemannZeta_residue_one.mul t; rw [one_mul] at eq; apply eq.congr'
  filter_upwards [self_mem_nhdsWithin (a := (1 : ℂ)) (s := {(1 : ℂ)}ᶜ)] with x hx
  change (x - 1) * riemannZeta x * slope (fun z : ℂ => riemannZeta (z - k)) 1 x = _
  rw [slope_def_field, zero, sub_zero]; dsimp [Z]
  field_simp [sub_ne_zero.mpr (show x ≠ 1 from hx)]

private lemma smooth {k : ℕ} {x : ℂ} (nx : x ≠ 1) (kx : x - k ≠ 1) :
    DifferentiableAt ℂ (Z k) x :=
  (differentiableAt_riemannZeta nx).mul
    ((differentiableAt_riemannZeta kx).comp x ((differentiableAt_id).sub_const _))

private lemma normalized {w : ℕ} (hw : 4 ≤ w) (even : Even w) :
    let E := ModularForm.E (show 3 ≤ w by omega)
    let c := (qExpansion 1 E).coeff 1
    let g := c⁻¹ • E
    c ≠ 0 ∧
      (qExpansion 1 g).coeff 1 = 1 ∧
        ∀ n, 0 < n → (qExpansion 1 g).coeff n = sig (w - 1) n := by
  intro E c g; let b : ℂ := -(2 * (w : ℂ) / (bernoulli w : ℂ))
  have eq (n : ℕ) (nz : 0 < n) : (qExpansion 1 E).coeff n = b * sig (w - 1) n := by
    simpa only [E, b, sig, ite_eq_right nz.ne'] using
      E_qExpansion_coeff (by omega : 3 ≤ w) even n
  have ec : c = b := by simpa [c, sig] using eq 1 (by decide)
  have bn : b ≠ 0 :=
    neg_ne_zero.mpr
      (div_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast (by omega : w ≠ 0)))
        (bernNZ hw even))
  have each (n : ℕ) (nz : 0 < n) : (qExpansion 1 g).coeff n = sig (w - 1) n := by
    change (qExpansion 1 (c⁻¹ • (⇑E))).coeff n = _
    rw [ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
      PowerSeries.coeff_smul, smul_eq_mul, eq n nz, ec, ← mul_assoc, inv_mul_cancel₀ bn,
      one_mul]
  exact ⟨ec.trans_ne bn, by simpa [sig] using each 1 (by decide), each⟩

private lemma repair {f : ℂ → ℂ} {a v : ℂ} (lim : Tendsto f (𝓝[≠] a) (𝓝 v))
    (hd : ∀ᶠ x in 𝓝[≠] a, DifferentiableAt ℂ f x) :
    AnalyticAt ℂ (Function.update f a v) a := by
  apply
    Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _
      (continuousAt_update_same.mpr lim)
  filter_upwards [hd, self_mem_nhdsWithin (a := a) (s := { a }ᶜ)] with x dx nx
  apply dx.congr_of_eventuallyEq
  filter_upwards [isOpen_compl_singleton.mem_nhds nx] with y ny
  exact Function.update_of_ne ny ..

private lemma pole {f : ℂ → ℂ} {a v : ℂ} (nz : v ≠ 0)
    (lim : Tendsto (fun z => (z - a) * f z) (𝓝[≠] a) (𝓝 v))
    (hd : ∀ᶠ x in 𝓝[≠] a, DifferentiableAt ℂ f x) :
    MeromorphicAt f a ∧ meromorphicOrderAt f a = -1 := by
  let g := Function.update (fun z => (z - a) * f z) a v
  have an : AnalyticAt ℂ g a :=
    repair lim (hd.mono fun x dx => ((differentiableAt_id.sub_const a).mul dx))
  have e : ∀ᶠ z in 𝓝[≠] a, f z = (z - a) ^ (-1 : ℤ) • g z := by
    filter_upwards [self_mem_nhdsWithin (a := a) (s := { a }ᶜ)] with z hz; dsimp only [g]
    rw [Function.update_of_ne hz, zpow_neg_one, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (sub_ne_zero.mpr hz), one_mul]
  have m : MeromorphicAt f a :=
    (show MeromorphicAt (fun z : ℂ => (z - a) ^ (-1 : ℤ) * g z) a from
          ((analyticAt_id.sub analyticAt_const).meromorphicAt.zpow _).mul
            an.meromorphicAt).congr
      (e.mono fun _ h => h.symm)
  exact ⟨m, (meromorphicOrderAt_eq_int_iff m).mpr ⟨g, an, by simpa [g] using nz, e⟩⟩

private lemma continuation {w : ℕ} (hw : 4 ≤ w) (ev : Even w) :
    let k := w - 1
    let F := Function.update (Z k) 1 (deriv riemannZeta (1 - k))
    MeromorphicOn F univ ∧
      (∀ x : ℂ, x ≠ w → AnalyticAt ℂ F x) ∧
        meromorphicOrderAt F (w : ℂ) = -1 ∧
          Tendsto (fun s : ℂ => (s - w) * F s) (𝓝[≠] (w : ℂ)) (𝓝 (riemannZeta w)) := by
  intro k F
  have e : (w : ℂ) = k + 1 := by
    dsimp [k]; push_cast [Nat.cast_sub (by omega : 1 ≤ w)]; ring
  have ne : (w : ℂ) ≠ 1 := by exact_mod_cast (by omega : w ≠ 1)
  have nez : (1 : ℂ) - k ≠ 1 := by intro h; apply ne; linear_combination e - h
  have zero : riemannZeta (1 - k) = 0 := by
    obtain ⟨m, hm⟩ := ev
    have h : (1 : ℂ) - k = -2 * (((m - 2 : ℕ) : ℂ) + 1) := by
      dsimp [k]
      push_cast [Nat.cast_sub (by omega : 1 ≤ w), Nat.cast_sub (by omega : 2 ≤ m)]
      have e : (w : ℂ) = m + m := by exact_mod_cast hm
      linear_combination -e
    rw [h]; exact riemannZeta_neg_two_mul_nat_add_one _
  have smoothF {x : ℂ} (n1 : x ≠ 1) (nw : x ≠ w) : DifferentiableAt ℂ F x := by
    apply
      (smooth (k := k) n1
          (fun h => nw (by linear_combination h - e))).congr_of_eventuallyEq
    filter_upwards [isOpen_compl_singleton.mem_nhds n1] with z nz
    exact Function.update_of_ne nz ..
  have at1 : AnalyticAt ℂ F 1 :=
    repair (cancel zero nez)
      (by
        filter_upwards [self_mem_nhdsWithin (a := (1 : ℂ)) (s := {(1 : ℂ)}ᶜ),
          eventually_nhdsWithin_of_eventually_nhds
            (isOpen_compl_singleton.mem_nhds ne.symm)] with
          z n1 nw
        exact
          smooth (k := k) n1
            (fun h => nw (by change z = (w : ℂ); linear_combination h - e)))
  have away (x : ℂ) (nw : x ≠ w) : AnalyticAt ℂ F x := by
    by_cases n1 : x = 1
    · simpa only [n1] using at1
    apply DifferentiableOn.analyticAt (s := {(1 : ℂ), (w : ℂ)}ᶜ)
    · intro z hz
      exact
        (smoothF (fun h => hz (Or.inl h)) (fun h => hz (Or.inr h))).differentiableWithinAt
    · exact
        ((Set.finite_singleton (w : ℂ)).insert 1).isClosed.isOpen_compl.mem_nhds
          (by simp [nw, n1])
  have lim : Tendsto (fun s : ℂ => (s - w) * F s) (𝓝[≠] (w : ℂ)) (𝓝 (riemannZeta w)) :=
    (res k e ne).congr'
      (by
        filter_upwards [eventually_nhdsWithin_of_eventually_nhds
            (isOpen_compl_singleton.mem_nhds ne)] with
          x nx
        dsimp only [F]; rw [Function.update_of_ne nx])
  have p :=
    pole (riemannZeta_ne_zero_of_one_lt_re (by
      rw [Complex.natCast_re]; exact_mod_cast (by omega : 1 < w)))
      lim
      (by
        filter_upwards [self_mem_nhdsWithin (a := (w : ℂ)) (s := {(w : ℂ)}ᶜ)] with z nz
        exact (away z nz).differentiableAt)
  refine ⟨fun x _ => ?_, away, p.2, lim⟩; by_cases h : x = w
  · simpa only [h] using p.1
  · exact (away x h).meromorphicAt

/-- **The Eisenstein L-series and its removable value at one.**
For even $k\ge4$, normalize the level-one Eisenstein series of weight $k$ so that its $n$th
coefficient is $\sigma_{k-1}(n)$ for $n\ge1$. Then $\sum_{n\ge1}\sigma_{k-1}(n)n^{-s}$ converges
absolutely exactly for $\operatorname{Re}s>k$, where it equals $\zeta(s)\zeta(s-k+1)$. Its
continuation has a single simple pole, at $s=k$ with residue $\zeta(k)$. At $s=1$ the trivial zero
$\zeta(2-k)=0$ cancels the pole of $\zeta$, and the value is $\zeta'(2-k)$.

Source: J. S. Milne, [*Modular Functions and Modular
Forms*](https://www.jmilne.org/math/CourseNotes/MF.pdf), v1.31, §5, Lemma 5.25 and the
worked Dirichlet series on pp. 78–79. The exact abscissa, pole and removable value are
derived here.
-/
public theorem normalized_eisenstein_lseries_zeta_product_pole_and_cancellation (w : ℕ)
    (hw : 4 ≤ w) (ev : Even w) :
    let E := ModularForm.E (show 3 ≤ w by omega)
    let c := (qExpansion 1 E).coeff 1
    let g := c⁻¹ • E
    let a (n : ℕ) := (qExpansion 1 g).coeff n
    let F :=
      Function.update (fun s : ℂ => riemannZeta s * riemannZeta (s - (w - 1 : ℕ))) 1
        (deriv riemannZeta (2 - w))
    (qExpansion 1 E).coeff 0 = 1 ∧
      c ≠ 0 ∧
        a 1 = 1 ∧
          (∀ n, 0 < n → a n = (ArithmeticFunction.sigma (w - 1) n : ℂ)) ∧
            (∀ s : ℂ, LSeriesSummable a s ↔ w < s.re) ∧
              (∀ s : ℂ, w < s.re → LSeriesHasSum a s (F s)) ∧
                F 1 = deriv riemannZeta (2 - w) ∧
                  MeromorphicOn F univ ∧
                    (∀ s : ℂ, s ≠ w → AnalyticAt ℂ F s) ∧
                      meromorphicOrderAt F (w : ℂ) = -1 ∧
                        Tendsto (fun s : ℂ => (s - w) * F s) (𝓝[≠] (w : ℂ))
                          (𝓝 (riemannZeta w)) := by
  intro E c g a F; obtain ⟨cn, one, ac⟩ := normalized hw ev
  have ak : ∀ {n}, n ≠ 0 → a n = sig (w - 1) n := fun {n} h => ac n (Nat.pos_of_ne_zero h)
  have kC : (1 : ℂ) - ((w - 1 : ℕ) : ℂ) = 2 - w := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ w)]; ring
  have kR : ((w - 1 : ℕ) : ℝ) + 1 = w := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ w)]; ring
  have h := continuation hw ev; dsimp only at h; rw [kC] at h
  refine
    ⟨E_qExpansion_coeff_zero _ ev, cn, one, ac, fun s =>
      (LSeriesSummable_congr s ak).trans (by rw [converges, kR]), ?_,
      Function.update_self .., h⟩
  intro s hs
  have ne : s ≠ 1 := fun e => by
    rw [e, one_re] at hs; have : (4 : ℝ) ≤ w := by exact_mod_cast hw
    linarith
  rw [show F s = Z (w - 1) s from Function.update_of_ne ne ..]
  change HasSum (LSeries.term a s) _
  rw [show LSeries.term a s = LSeries.term (sig (w - 1)) s from
      funext (LSeries.term_congr ak s)]
  exact sums _ (kR ▸ hs)


end ModularForm

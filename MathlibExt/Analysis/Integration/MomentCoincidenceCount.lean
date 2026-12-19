/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Order.Fin.Tuple
import Mathlib.Tactic.Linarith

/-! # Coincidence points forced by matching integral moments -/

public section

open Set MeasureTheory

namespace intervalIntegral

private lemma insert_endpoints {n : ℕ} {a b : ℝ} (hab : a < b) {F : ℝ → ℝ}
    {z : Fin n → ℝ} (hz : StrictMono z) (hI : ∀ i, z i ∈ Ioo a b ∧ F (z i) = 0)
    (ha : F a = 0) (hb : F b = 0) : ∃ v : Fin (n + 2) → ℝ, StrictMono v ∧
      ∀ i, v i ∈ Icc a b ∧ F (v i) = 0 := by
  let s : Fin (n + 1) → ℝ := Fin.snoc z b
  have hs : StrictMono s := by
    intro i j hij
    induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last => exact (lt_irrefl _ hij).elim
      | cast i => simpa [s] using (hI i).1.2
    | cast j =>
      induction i using Fin.lastCases with
      | last => exact (not_lt_of_ge (Fin.le_last _) hij).elim
      | cast i => simpa [s] using hz (Fin.castSucc_lt_castSucc_iff.mp hij)
  refine ⟨Fin.cons a s, Fin.strictMono_cons.mpr ⟨fun i => ?_, hs⟩, fun i => ?_⟩
  · induction i using Fin.lastCases with
    | last => simpa [s] using hab
    | cast i => simpa [s] using (hI i).1.1
  · induction i using Fin.cases with
    | zero => simpa using And.intro (left_mem_Icc.mpr hab.le) ha
    | succ j =>
      induction j using Fin.lastCases with
      | last => simpa [s] using And.intro (right_mem_Icc.mpr hab.le) hb
      | cast i => simpa [s] using And.intro (Ioo_subset_Icc_self (hI i).1) (hI i).2

private lemma moment_zeros {a b : ℝ} (hab : a < b) (n : ℕ) (f : ℝ → ℝ) (hf : Continuous f)
    (hm : ∀ k < n, (∫ t in a..b, f t * t ^ k) = 0) :
    ∃ z : Fin n → ℝ, StrictMono z ∧ ∀ i, z i ∈ Ioo a b ∧ f (z i) = 0 := by
  induction n generalizing f with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    let F (x : ℝ) := ∫ t in a..x, f t
    have hF (x : ℝ) : HasDerivAt F (f x) x := (hf.integral_hasStrictDerivAt a x).hasDerivAt
    have hFc : Continuous F := continuous_iff_continuousAt.mpr fun x => (hF x).continuousAt
    have hFa : F a = 0 := by simp [F]
    have hFb : F b = 0 := by simpa [F] using hm 0 (Nat.zero_lt_succ n)
    have hdrop (k : ℕ) (hk : k < n) : (∫ t in a..b, F t * t ^ k) = 0 := by
      have hp (x : ℝ) : HasDerivAt (fun t : ℝ => t ^ (k + 1)) (((k : ℝ) + 1) * x ^ k) x := by
        simpa using hasDerivAt_pow (k + 1) x
      have h := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a := a) (b := b) hFc.continuousOn
        (continuous_pow (k + 1)).continuousOn (fun x _ => hF x) (fun x _ => hp x)
        (hf.intervalIntegrable a b)
        ((continuous_const.mul (continuous_pow k)).intervalIntegrable a b)
      change (∫ t in a..b, F t * (((k : ℝ) + 1) * t ^ k)) = _ at h
      simp only [hFa, hFb, zero_mul, hm (k + 1) (by omega), sub_self] at h
      have he (t : ℝ) : F t * (((k : ℝ) + 1) * t ^ k) = ((k : ℝ) + 1) * (F t * t ^ k) := by ring
      simp_rw [he] at h; rw [integral_const_mul] at h
      exact (mul_eq_zero.mp h).resolve_left (by positivity)
    obtain ⟨z, hz, hI⟩ := ih F hFc hdrop
    obtain ⟨v, hv, hV⟩ := insert_endpoints hab hz hI hFa hFb
    have hrolle (i : Fin (n+1)) := exists_hasDerivAt_eq_zero (hv (Fin.castSucc_lt_succ (i := i)))
      hFc.continuousOn ((hV _).2.trans (hV _).2.symm) (fun x _ => hF x)
    choose y hy hy₀ using hrolle
    refine ⟨y, fun i j hij => (hy i).2.trans_le ((hv.monotone
      (Fin.succ_le_castSucc_iff.mpr hij)).trans (hy j).1.le), fun i => ?_⟩
    exact ⟨⟨((hV _).1.1.trans_lt (hy i).1), ((hy i).2.trans_le (hV _).1.2)⟩, hy₀ i⟩

/-- **Matching finitely many moments forces distinct interior coincidence points.**
Let $f,g$ be continuous real functions on $[a,b]$ with $a<b$. If their integrals against $t^k$
agree for $k=0,\ldots,n-1$, where $n$ is a nonnegative integer, then there are $n$ strictly
increasing points in $(a,b)$ at each of which $f$ and $g$ agree.

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §5.2,
Exercise 5.2.7, p. 198, asks for a coincidence point in the closed interval when the two
integrals agree. The interior conclusion and the extension to $n$ moments are derived here. -/
theorem exists_strictMono_coincidences_of_moments {a b : ℝ} (hab : a < b) (n : ℕ)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (h : ∀ k < n, (∫ t in a..b, f t * t ^ k) = ∫ t in a..b, g t * t ^ k) :
    ∃ z : Fin n → ℝ, StrictMono z ∧ ∀ i, z i ∈ Ioo a b ∧ f (z i) = g (z i) := by
  let d (x : ℝ) := (f - g) (projIcc a b hab.le x)
  have hd : Continuous d := (hf.sub hg).domRestrict.comp continuous_projIcc
  have he {x : ℝ} (hx : x ∈ Icc a b) : d x = f x - g x := by
    simp [d, projIcc_of_mem hab.le hx]
  have hm (k : ℕ) (hk : k < n) : (∫ t in a..b, d t * t ^ k) = 0 := by
    have hI : EqOn (fun t => d t * t ^ k) (fun t => f t * t ^ k - g t * t ^ k) (uIcc a b) := by
      rw [uIcc_of_le hab.le]; intro t ht; simp [he ht, sub_mul]
    have hi {u : ℝ → ℝ} (hu : ContinuousOn u (Icc a b)) :
        IntervalIntegrable (fun t => u t * t ^ k) volume a b :=
      (hu.mul (continuous_pow k).continuousOn).intervalIntegrable_of_Icc hab.le
    rw [integral_congr hI, integral_sub (hi hf) (hi hg), h k hk, sub_self]
  obtain ⟨z, hz, hI⟩ := moment_zeros hab n d hd hm
  exact ⟨z, hz, fun i => ⟨(hI i).1, sub_eq_zero.mp ((he (Ioo_subset_Icc_self (hI i).1)).symm.trans
    (hI i).2)⟩⟩

end intervalIntegral

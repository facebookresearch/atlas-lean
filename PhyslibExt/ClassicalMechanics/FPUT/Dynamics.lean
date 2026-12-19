/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.ClassicalMechanics.FPUT
import MathlibExt.Analysis.ODE.CompactSupportGlobal
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Existence and nonlinear mode energies for the FPUT chain

## i. Overview

Confining springs bound every displacement and momentum on a fixed energy level. Cutting off the
vector field outside this bound gives a complete field; the cutoff does not change the energy
or the resulting motion. Without confinement the same polynomial equations still admit local
solutions. Their initial velocities distinguish genuine energy changes from a change of basis.

## ii. Key results

* `FPUT.exists_global_solution`: a global solution for every initial state when the quartic
  coefficient is positive or both nonlinearities vanish.
* `FPUT.exists_modeEnergy_ne`: with two or more sites, a nonzero nonlinearity changes at least
  one harmonic energy along some solution.

## iii. Table of contents

* Polynomial dynamics and conservation along scalar multiples of the field
* Energy bounds and continuation
* The exceptional one-site chain and a many-site nonlinear witness

## iv. References

* E. Fermi, J. Pasta and S. Ulam, *Studies of Nonlinear Problems. I*, LA-1940 (1955),
  Eqs. (1)–(2) and (5b).
* T. Dauxois, M. Peyrard and S. Ruffo, arXiv:nlin/0501053v2, §1, Eqs. (1)–(2).
-/

@[expose] public section

noncomputable section

open DiscreteSine Matrix Metric Real Set
open scoped Topology

namespace FPUT

/-- Phase space for `n` moving sites: a pair `(q, p)` of real displacement and momentum vectors.
Sources: Dauxois, Peyrard and Ruffo, arXiv:nlin/0501053v2, §1, Eq. (1). -/
private abbrev State (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ)

/-- The phase velocity at `(q, p)` is `(p, F(q))`, where `F` is the fixed-end force for the
real nonlinear coefficients `α, β` and unit masses.
Sources: LA-1940, Eqs. (1)–(2); arXiv:nlin/0501053v2, §1, Eq. (1). -/
private def field {n : ℕ} (α β : ℝ) (z : State n) : State n := (z.2, force α β z.1)

private lemma smooth_field {n : ℕ} (α β : ℝ) : ContDiff ℝ 1 (field (n := n) α β) := by
  have h (j : Fin (n + 1)) : ContDiff ℝ 1 (fun z : State n ↦ difference z.1 j) := by
    unfold difference
    apply ContDiff.sub
    · cases j using Fin.lastCases <;> simp only [Fin.snoc_last, Fin.snoc_castSucc] <;> fun_prop
    · cases j using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ] <;> fun_prop
  apply ContDiff.prodMk contDiff_snd
  apply contDiff_pi.mpr
  intro i
  unfold force divergence tension
  fun_prop (disch := assumption)

private lemma coordinates {n : ℕ} {z : ℝ → State n} {v : State n} {t : ℝ}
    (h : HasDerivAt z v t) :
    (∀ i, HasDerivAt (fun s ↦ (z s).1 i) (v.1 i) t) ∧
    ∀ i, HasDerivAt (fun s ↦ (z s).2 i) (v.2 i) t :=
  ⟨hasDerivAt_pi.mp ((hasFDerivAt_fst (𝕜 := ℝ) (p := z t)).comp_hasDerivAt t h),
    hasDerivAt_pi.mp ((hasFDerivAt_snd (𝕜 := ℝ) (p := z t)).comp_hasDerivAt t h)⟩

private lemma scaled_energy {n : ℕ} {α β : ℝ} {z : ℝ → State n} {c t : ℝ}
    (h : HasDerivAt z (c • field α β (z t)) t) :
    HasDerivAt (fun s ↦ hamiltonian α β (z s).1 (z s).2) 0 t := by
  obtain ⟨hq, hp⟩ := coordinates h
  apply (hamiltonian_hasDerivAt α β hq hp).congr_deriv
  simp only [field, Prod.smul_fst, Prod.smul_snd, dotProduct, Pi.smul_apply, smul_eq_mul]
  simp_rw [mul_left_comm ((z t).2 _) c]
  simp_rw [mul_assoc]
  exact sub_self _

private lemma potential_bound (α β : ℝ) (h : 0 < β ∨ (α = 0 ∧ β = 0)) :
    ∃ C ≥ (0 : ℝ), ∀ r, r ^ 2 / 2 - C ≤ potential α β r := by
  rcases h with hb | ⟨rfl, rfl⟩
  · let A := |α| / 3
    let B := β / 4
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have hB : 0 < B := by dsimp [B]; positivity
    let R := A / B
    have hR : 0 ≤ R := div_nonneg hA hB.le
    refine ⟨A * R ^ 3, by positivity, fun r ↦ ?_⟩
    have H := neg_abs_le (α * r ^ 3)
    rw [abs_mul, abs_pow] at H
    have h₄ : |r| ^ 4 = r ^ 4 := (show Even 4 by decide).pow_abs r
    unfold potential
    by_cases hr : |r| ≤ R
    · have h₃ : A * |r| ^ 3 ≤ A * R ^ 3 := by gcongr
      dsimp [A] at h₃ ⊢
      nlinarith [mul_nonneg hb.le (show 0 ≤ r ^ 4 by positivity)]
    · have hr' : A ≤ |r| * B := (div_le_iff₀ hB).mp (le_of_not_ge hr)
      have hdom := mul_le_mul_of_nonneg_right hr' (show 0 ≤ |r| ^ 3 by positivity)
      have hC : 0 ≤ A * R ^ 3 := by positivity
      dsimp [A, B] at hdom hC ⊢
      nlinarith [show |r| * (β / 4) * |r| ^ 3 = β / 4 * r ^ 4 by rw [← h₄]; ring]
  · exact ⟨0, le_rfl, by simp [potential]⟩

private lemma bound_of_differences {m : ℕ} (q : Fin (m + 1) → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ j, |difference q j| ≤ B) (i : Fin (m + 1)) : |q i| ≤ (m + 1 : ℝ) * B := by
  have aux (j : Fin (m + 1)) : |q j| ≤ ((j.val : ℝ) + 1) * B := by
    induction j using Fin.induction with
    | zero =>
      have hz : difference q 0 = q 0 := by
        change Fin.snoc (α := fun _ ↦ ℝ) q 0 (0 : Fin (m+1)).castSucc -
          Fin.cons (α := fun _ ↦ ℝ) 0 q 0 = _
        rw [Fin.snoc_castSucc, Fin.cons_zero, sub_zero]
      simpa only [hz, Fin.val_zero, Nat.cast_zero, zero_add, one_mul] using h 0
    | succ j ih =>
      have hs : difference q j.succ.castSucc = q j.succ - q j.castSucc := by
        change Fin.snoc (α := fun _ ↦ ℝ) q 0 j.succ.castSucc -
          Fin.cons (α := fun _ ↦ ℝ) 0 q j.castSucc.succ = _
        rw [Fin.snoc_castSucc, Fin.cons_succ]
      have H := h j.succ.castSucc
      rw [hs] at H
      have ht := abs_add_le (q j.succ - q j.castSucc) (q j.castSucc)
      rw [sub_add_cancel] at ht
      simp only [Fin.val_castSucc] at ih
      simp only [Fin.val_succ, Nat.cast_succ]
      linarith
  have hi : (i.val : ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  exact (aux i).trans (mul_le_mul_of_nonneg_right (by linarith) hB)

private lemma level_bound {n : ℕ} (hn : 0 < n) (α β E : ℝ)
    (h : 0 < β ∨ (α = 0 ∧ β = 0)) : ∃ R > (0 : ℝ), ∀ z : State n,
    hamiltonian α β z.1 z.2 ≤ E → ‖z‖ ≤ R := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨C, hC, hV⟩ := potential_bound α β h
  let K := 2 * (E + (m + 2 : ℝ) * C)
  let B := |K| + 1
  have hb : 0 < B := by dsimp [B]; positivity
  refine ⟨(m + 1 : ℝ) * B, by positivity, fun z he ↦ ?_⟩
  have hbonds := Finset.sum_le_sum (s := Finset.univ)
    (fun (j : Fin (m + 1 + 1)) _ ↦ hV (difference z.1 j))
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_succ, ← Finset.sum_div] at hbonds
  simp only [hamiltonian, ← Finset.sum_div] at he
  have hsum : (∑ i, z.2 i ^ 2) + (∑ j, difference z.1 j ^ 2) ≤ K := by
    dsimp [K]; linarith
  have bound {a : ℝ} (ha : a ^ 2 ≤ K) : |a| ≤ B := by
    dsimp [B]; nlinarith [sq_abs a, sq_nonneg (|a| - 1), le_abs_self K]
  have hq (j) : |difference z.1 j| ≤ B := by
    apply bound
    have H := Finset.single_le_sum (f := fun j ↦ difference z.1 j ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ j)
    linarith [Finset.sum_nonneg (s := Finset.univ) (fun (i : Fin (m+1)) _ ↦ sq_nonneg (z.2 i))]
  have hp (i) : |z.2 i| ≤ B := by
    apply bound
    have H := Finset.single_le_sum (f := fun i ↦ z.2 i ^ 2)
      (fun i _ ↦ sq_nonneg _) (Finset.mem_univ i)
    linarith [Finset.sum_nonneg (s := Finset.univ) (fun j _ ↦ sq_nonneg (difference z.1 j))]
  rw [Prod.norm_def, max_le_iff]
  have hR : 0 ≤ (m + 1 : ℝ) * B := by positivity
  exact ⟨(pi_norm_le_iff_of_nonneg hR).mpr (bound_of_differences z.1 hb.le hq),
    (pi_norm_le_iff_of_nonneg hR).mpr fun i ↦ (hp i).trans
      (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hb.le])⟩

/-- For any `n ≥ 1`, any real coefficients with `β > 0` or `α = β = 0`, and any initial
real displacements and momenta, the fixed-end equations have a solution through those data
at time zero defined at every real time.
Sources: derived here by energy confinement for the Hamiltonian in arXiv:nlin/0501053v2,
Eq. (1), with the quartic potential corresponding to LA-1940, Eq. (2). -/
theorem exists_global_solution {n : ℕ} (hn : 0 < n) {α β : ℝ} (h : 0 < β ∨ (α = 0 ∧ β = 0))
    (q₀ p₀ : Fin n → ℝ) : ∃ q p, q 0 = q₀ ∧ p 0 = p₀ ∧ IsSolutionOn α β univ q p := by
  obtain ⟨R, hR, hbound⟩ := level_bound hn α β (hamiltonian α β q₀ p₀) h
  let b : ContDiffBump (0 : State n) := ⟨R, R + 1, hR, by linarith⟩
  let g : State n → State n := fun z ↦ b z • field α β z
  have hg : ContDiff ℝ 1 g := b.contDiff.smul (smooth_field α β)
  have hc : HasCompactSupport g := b.hasCompactSupport.smul_right
  obtain ⟨z, hz, hd⟩ := ODE.exists_global_of_compactSupport hg hc (q₀, p₀)
  have hE (t) := scaled_energy (hd t)
  have inv (t) : hamiltonian α β (z t).1 (z t).2 = hamiltonian α β q₀ p₀ := by
    rw [← show hamiltonian α β (z 0).1 (z 0).2 = hamiltonian α β q₀ p₀ by rw [hz]]
    exact is_const_of_deriv_eq_zero (fun t ↦ (hE t).differentiableAt) (fun t ↦ (hE t).deriv) t 0
  refine ⟨fun t ↦ (z t).1, fun t ↦ (z t).2, congrArg Prod.fst hz, congrArg Prod.snd hz,
    hn, fun t _ ↦ ?_⟩
  have hb : b (z t) = 1 := b.one_of_mem_closedBall (by
    simpa only [mem_closedBall, dist_zero_right] using hbound (z t) (inv t).le)
  have der := hd t
  change HasDerivAt z (b (z t) • field α β (z t)) t at der
  rw [hb, one_smul] at der
  exact coordinates der

/-- With one moving mass, any real `α` and `β = 0`, the only harmonic mode energy is constant
between any two times in an open connected interval of a solution, even when `α ≠ 0`.
Sources: derived here by the cancellation of the opposite cubic bonds in LA-1940, Eq. (1). -/
theorem one_modeEnergy_eq {α : ℝ} {I : Set ℝ} {q p : ℝ → Fin 1 → ℝ}
    (h : IsSolutionOn α 0 I q p) (ho : IsOpen I) (hc : IsPreconnected I) {s t : ℝ}
    (hs : s ∈ I) (ht : t ∈ I) : modeEnergy (q s) (p s) 0 = modeEnergy (q t) (p t) 0 := by
  have eqH (x : ℝ) : modeEnergy (q x) (p x) 0 = hamiltonian α 0 (q x) (p x) := by
    simpa only [Fin.sum_univ_one, hamiltonian_one] using sum_modeEnergy (q x) (p x)
  rw [eqH, eqH, h.hamiltonian_eq ho hc hs ht]

private lemma state_derivative {n : ℕ} {α β : ℝ} {I : Set ℝ} {q p : ℝ → Fin n → ℝ}
    (h : IsSolutionOn α β I q p) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun t ↦ (q t, p t)) (field α β (q t, p t)) t :=
  (hasDerivAt_pi.mpr (h.2 t ht).1).prodMk (hasDerivAt_pi.mpr (h.2 t ht).2)

/-- Any solution on a connected open time set containing an initial time `t₀` extends to one on all
of `ℝ` when the real coefficients satisfy `β > 0` or `α = β = 0`. Extension means agreement
of both the displacements and the momenta at every time of the original solution.
Sources: derived here by uniqueness and the energy bound for arXiv:nlin/0501053v2, Eq. (1),
with the quartic term from LA-1940, Eq. (2). -/
theorem IsSolutionOn.exists_extension {n : ℕ} {α β : ℝ} {I : Set ℝ} {q p : ℝ → Fin n → ℝ}
    (h : IsSolutionOn α β I q p) (hb : 0 < β ∨ (α = 0 ∧ β = 0)) (ho : IsOpen I)
    (hc : IsPreconnected I) {t₀ : ℝ} (h0 : t₀ ∈ I) :
    ∃ Q P, IsSolutionOn α β univ Q P ∧ EqOn q Q I ∧ EqOn p P I := by
  obtain ⟨Q₀, P₀, hQ, hP, sol₀⟩ := exists_global_solution h.1 hb (q t₀) (p t₀)
  let Q := fun t ↦ Q₀ (t - t₀)
  let P := fun t ↦ P₀ (t - t₀)
  have sol : IsSolutionOn α β univ Q P := ⟨h.1, fun t _ ↦
    ⟨fun i ↦ ((sol₀.2 (t - t₀) (mem_univ _)).1 i).comp_sub_const t t₀,
     fun i ↦ ((sol₀.2 (t - t₀) (mem_univ _)).2 i).comp_sub_const t t₀⟩⟩
  let u := fun t ↦ (q t, p t)
  let v := fun t ↦ (Q t, P t)
  have hu (t) (ht : t ∈ I) : HasDerivAt u (field α β (u t)) t := state_derivative h ht
  have hv (t) : HasDerivAt v (field α β (v t)) t := state_derivative sol (mem_univ t)
  have near (x : ℝ) (hx : x ∈ I) : ∀ᶠ t in 𝓝[I] x, (u x = v x ↔ u t = v t) := by
    by_cases he : u x = v x
    · have smooth : ContDiffAt ℝ 1 (field (n := n) α β) (u x) := (smooth_field α β).contDiffAt
      obtain ⟨K, S, hS, hLip⟩ := smooth.exists_lipschitzOnWith
      have hSp : S ∈ 𝓝 (v x) := he ▸ hS
      have eqv : u =ᶠ[𝓝 x] v := ODE_solution_unique_of_eventually (v := fun _ ↦ field α β)
        (s := fun _ ↦ S) (Filter.Eventually.of_forall (fun _ ↦ hLip))
        (by filter_upwards [ho.mem_nhds hx, (hu x hx).continuousAt hS] with t ht hst
            exact ⟨hu t ht, hst⟩)
        (by filter_upwards [(hv x).continuousAt hSp] with t hst
            exact ⟨hv t, hst⟩) he
      filter_upwards [eqv.filter_mono nhdsWithin_le_nhds] with t ht using iff_of_true he ht
    · have hne := ((hu x hx).continuousAt.ne_iff_eventually_ne (hv x).continuousAt).mp he
      filter_upwards [hne.filter_mono nhdsWithin_le_nhds] with t ht using iff_of_false he ht
  have hzero : u t₀ = v t₀ := by simpa only [u, v, Q, P, sub_self] using Prod.ext hQ.symm hP.symm
  have same (t : ℝ) (ht : t ∈ I) : u t = v t :=
    (hc.induction₂ (fun s t ↦ (u s = v s ↔ u t = v t)) near
      (fun _ _ _ _ _ _ ↦ Iff.trans) (fun _ _ _ _ ↦ Iff.symm) h0 ht).mp hzero
  exact ⟨Q, P, sol, fun t ht ↦ congrArg Prod.fst (same t ht),
    fun t ht ↦ congrArg Prod.snd (same t ht)⟩

private lemma local_solution {n : ℕ} (hn : 0 < n) (α β : ℝ) (q₀ p₀ : Fin n → ℝ) :
    ∃ ε > (0 : ℝ), ∃ q p, q 0 = q₀ ∧ p 0 = p₀ ∧ IsSolutionOn α β (Ioo (-ε) ε) q p := by
  obtain ⟨z, hz, ε, he, h⟩ := (smooth_field (n := n) α β).contDiffAt
    (x := (q₀, p₀)) |>.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  simp only [zero_sub, zero_add] at h
  exact ⟨ε, he, fun t ↦ (z t).1, fun t ↦ (z t).2, congrArg Prod.fst hz, congrArg Prod.snd hz,
    hn, fun t ht ↦ coordinates (h t ht)⟩

/-- For every `n ≥ 2` and real coefficients not both zero, some solution on a neighborhood
of zero has a mode whose harmonic energy differs from its initial value at a time in that
neighborhood. This is an existence statement, not a claim about every mode or solution.
Sources: derived here from LA-1940, Eqs. (1)–(2), and arXiv:nlin/0501053v2, §1, Eq. (2). -/
theorem exists_modeEnergy_ne {n : ℕ} (hn : 2 ≤ n) {α β : ℝ} (h : α ≠ 0 ∨ β ≠ 0) :
    ∃ ε > (0 : ℝ), ∃ q p : ℝ → Fin n → ℝ, IsSolutionOn α β (Ioo (-ε) ε) q p ∧
      ∃ k t, t ∈ Ioo (-ε) ε ∧ modeEnergy (q t) (p t) k ≠ modeEnergy (q 0) (p 0) k := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm] at hm
  subst n
  have coeff : ∃ a : ℝ, α * a ^ 2 + β * a ^ 3 ≠ 0 := by
    by_contra! H
    have h₁ := H 1
    have h₂ := H (-1)
    norm_num at h₁ h₂
    rcases h with h | h <;> exact h (by linarith)
  obtain ⟨a, ha⟩ := coeff
  let q₀ : Fin (m + 2) → ℝ := fun _ ↦ a
  let p₀ : Fin (m + 2) → ℝ := fun i ↦ if i = 0 then 1 else 0
  have left : difference q₀ 0 = a := by
    change Fin.snoc (α := fun _ ↦ ℝ) q₀ 0 (0 : Fin (m + 2)).castSucc -
      Fin.cons (α := fun _ ↦ ℝ) 0 q₀ 0 = a
    rw [Fin.snoc_castSucc, Fin.cons_zero, sub_zero]
  have right : difference q₀ (0 : Fin (m + 2)).succ = 0 := by
    change Fin.snoc (α := fun _ ↦ ℝ) q₀ 0 (0 : Fin (m + 1)).succ.castSucc -
      Fin.cons (α := fun _ ↦ ℝ) 0 q₀ (0 : Fin (m + 2)).succ = 0
    rw [Fin.snoc_castSucc, Fin.cons_succ]; exact sub_self a
  have atWall (A B : ℝ) : force A B q₀ 0 = -tension A B a := by
    change tension A B (difference q₀ (0 : Fin (m + 2)).succ) - tension A B (difference q₀ 0) = _
    rw [left, right]; simp [tension]
  obtain ⟨ε, he, q, p, hq, hp, sol⟩ := local_solution (n := m + 2) (by omega) α β q₀ p₀
  refine ⟨ε, he, q, p, sol, ?_⟩
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr he, he⟩
  by_contra! H
  have constant : (fun t ↦ hamiltonian 0 0 (q t) (p t)) =ᶠ[𝓝 0]
      (fun _ ↦ hamiltonian 0 0 (q 0) (p 0)) := by
    filter_upwards [Ioo_mem_nhds h0.1 h0.2] with t ht
    rw [← sum_modeEnergy, ← sum_modeEnergy]
    exact Finset.sum_congr rfl (fun k _ ↦ H k t ht)
  have hd := hamiltonian_hasDerivAt 0 0 (sol.2 0 h0).1 (sol.2 0 h0).2
  have hd₀ := (hasDerivAt_const 0 (hamiltonian 0 0 (q 0) (p 0))).congr_of_eventuallyEq constant
  have bad := hd.unique hd₀
  rw [hp, hq] at bad
  simp only [dotProduct, p₀, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, atWall, tension] at bad
  exact ha (by linarith)

end FPUT

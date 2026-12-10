/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.MaynardSieve.AssemblyS1
public import MathlibExt.NumberTheory.MaynardSieve.Profile.Marginal
import MathlibExt.NumberTheory.MaynardSieve.AssemblyS2.GSums
import MathlibExt.NumberTheory.MaynardSieve.Diagonal.Basic
import MathlibExt.NumberTheory.MaynardSieve.Multiplicative.Asymptotic
import MathlibExt.NumberTheory.MaynardSieve.Multiplicative.Tails
import MathlibExt.NumberTheory.MaynardSieve.RiemannSum.LogWeightedSums
import Mathlib.Tactic

/-!
# Maynard's sieve: the main term of `S₂`

For a smooth Maynard profile `F`, its `m`-th marginal `F_m` (`maynardMarginal`), `M = ⌊e^L⌋` and
`W` divisible by every prime `p ≤ D`, the sum
`∑_u ∏_{i ≠ m} (g(uᵢ)/φ(uᵢ)²) F_m(log u / L)²` over `u` in the box with `u_m = 1` and `∏ uᵢ`
squarefree and coprime to `W` is asymptotic to `((φ(W)/W) L)^{k-1} J_k^{(m)}(F)`
(`tendsto_sum_prod_maynardMarginal_sq_div`). This is the main term of Maynard's `S₂` after the
diagonalisation and the evaluation of `y^{(m)}`.

The proof reindexes the tuples with `u_m = 1` by the coordinates `i ≠ m`, removes the pairwise
coprimality with `abs_sum_prod_sfWeight_sub_le_of_fintype` (a version of
`abs_sum_prod_sfWeight_sub_le` over any finite index type), and applies the Riemann-sum asymptotic
`tendsto_sum_prod_mul_div_pow_of_fintype` with the one-dimensional asymptotic of
`∑_{u ≤ x, (u, W) = 1} μ(u)² g(u)/φ(u)²`.

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015), 383-413
(numbering of arXiv:1311.4600v3), Lemma 6.3.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MaynardSieve

open Finset Filter Topology MathlibExt.NumberTheory.GPYMaynard

variable {k : ℕ} {F : (Fin k → ℝ) → ℝ}

/-- **Removing the pairwise coprimality, over any finite index type.** The version of
`abs_sum_prod_sfWeight_sub_le` for tuples indexed by a finite type `ι`: for `f ≥ 0` multiplicative
and `|G| ≤ G_max`, dropping the condition that `∏ uᵢ` be squarefree and coprime to `W` from the
sum of `(∏ f(uᵢ)) G(u)` over `u ∈ [1, M]^ι` costs at most
`G_max |ι|² (∑_{D < p ≤ M} f(p)²) (∑_{v ≤ M} μ(v)² 1_{(v, W) = 1} f(v))^{|ι|}`. -/
theorem abs_sum_prod_sfWeight_sub_le_of_fintype {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M W D : ℕ} (hWD : ∀ p, p.Prime → p ≤ D → p ∣ W) (f : ℕ → ℝ) (hf0 : ∀ n, 0 ≤ f n)
    (hfmul : ∀ a b, Nat.Coprime a b → f (a * b) = f a * f b)
    (G : (ι → ℕ) → ℝ) (GMax : ℝ) (hG : ∀ u, |G u| ≤ GMax) :
    |∑ u ∈ Fintype.piFinset (fun _ : ι => Icc 1 M), (∏ i, sfWeight W f (u i)) * G u -
        ∑ u ∈ Fintype.piFinset (fun _ : ι => Icc 1 M) with
          Squarefree (∏ i, u i) ∧ Nat.Coprime (∏ i, u i) W, (∏ i, f (u i)) * G u| ≤
      GMax * ((Fintype.card ι : ℝ) * Fintype.card ι) *
        (∑ p ∈ Icc 1 M with p.Prime ∧ D < p, f p ^ 2) *
        (∑ v ∈ Icc 1 M, sfWeight W f v) ^ Fintype.card ι := by
  set n := Fintype.card ι
  set e : ι ≃ Fin n := Fintype.equivFin ι
  have hre : ∀ H : (ι → ℕ) → ℝ, ∑ w ∈ sieveBox n M, H (w ∘ e) =
      ∑ u ∈ Fintype.piFinset (fun _ : ι => Icc 1 M), H u := by
    intro H
    refine sum_nbij' (fun w => w ∘ e) (fun u => u ∘ e.symm) ?_ ?_ ?_ ?_ ?_
    · intro w hw
      simp only [sieveBox, Fintype.mem_piFinset] at hw ⊢
      exact fun i => hw (e i)
    · intro u hu
      simp only [sieveBox, Fintype.mem_piFinset] at hu ⊢
      exact fun j => hu (e.symm j)
    · intro w _
      funext j
      simp
    · intro u _
      funext i
      simp
    · intro w _
      rfl
  have hprod : ∀ {β : Type} [CommMonoid β] (h : ℕ → β) (w : Fin n → ℕ),
      ∏ j, h (w j) = ∏ i, h ((w ∘ e) i) := fun h w => (Equiv.prod_comp e (fun j => h (w j))).symm
  have main := abs_sum_prod_sfWeight_sub_le (k := n) (M := M) hWD f hf0 hfmul
    (fun w => G (w ∘ e)) GMax (fun w => hG _)
  have h1 : ∑ w ∈ sieveBox n M, (∏ i, sfWeight W f (w i)) * G (w ∘ e) =
      ∑ u ∈ Fintype.piFinset (fun _ : ι => Icc 1 M), (∏ i, sfWeight W f (u i)) * G u := by
    rw [← hre]
    exact sum_congr rfl fun w _ => by rw [hprod (sfWeight W f) w]
  have h2 : ∑ w ∈ sieveBox n M with Squarefree (∏ i, w i) ∧ Nat.Coprime (∏ i, w i) W,
        (∏ i, f (w i)) * G (w ∘ e) =
      ∑ u ∈ Fintype.piFinset (fun _ : ι => Icc 1 M) with
        Squarefree (∏ i, u i) ∧ Nat.Coprime (∏ i, u i) W, (∏ i, f (u i)) * G u := by
    rw [sum_filter, sum_filter, ← hre]
    refine sum_congr rfl fun w _ => ?_
    rw [hprod f w, hprod (fun x : ℕ => x) w]
  rw [h1, h2] at main
  exact main

/-- Tuples with `u_m = 1` are tuples indexed by the coordinates `i ≠ m`: for `M ≥ 1`,
`∑_{u ∈ [1, M]^k, u_m = 1, ∏ uᵢ squarefree, (∏ uᵢ, W) = 1} H(u|_{i ≠ m})` equals the sum of `H(v)`
over `v ∈ [1, M]^{k-1}` with `∏ vᵢ` squarefree and coprime to `W`. -/
theorem sum_filter_eq_one_eq_sum_subtype {M : ℕ} (hM : 1 ≤ M) (m : Fin k) (W : ℕ)
    (H : ({i // i ≠ m} → ℕ) → ℝ) :
    ∑ u ∈ sieveBox k M with u m = 1 ∧ Squarefree (∏ i, u i) ∧ Nat.Coprime (∏ i, u i) W,
        H (fun i => u i) =
      ∑ v ∈ Fintype.piFinset (fun _ : {i // i ≠ m} => Icc 1 M) with
        Squarefree (∏ i, v i) ∧ Nat.Coprime (∏ i, v i) W, H v := by
  have hsub : ∀ u : Fin k → ℕ, u m = 1 → ∏ i : {i // i ≠ m}, u i = ∏ i, u i := by
    intro u hum
    rw [← prod_subtype (univ.erase m) (fun x => by simp) u]
    exact prod_erase _ (by rw [hum])
  set ext : ({i // i ≠ m} → ℕ) → Fin k → ℕ := fun v i => if h : i = m then 1 else v ⟨i, h⟩
    with hext
  have hext_m : ∀ v, ext v m = 1 := fun v => by simp [hext]
  have hext_val : ∀ v (i : {i // i ≠ m}), ext v i = v i := fun v i => by simp [hext, i.2]
  have hext_prod : ∀ v, ∏ i, ext v i = ∏ i, v i := fun v => by
    rw [← hsub _ (hext_m v)]
    exact prod_congr rfl fun i _ => hext_val v i
  refine sum_nbij' (fun u i => u i) ext ?_ ?_ ?_ ?_ ?_
  · intro u hu
    simp only [mem_filter] at hu
    obtain ⟨hu1, hum, hsq, hcop⟩ := hu
    simp only [mem_filter, Fintype.mem_piFinset]
    exact ⟨fun i => mem_Icc.mpr (mem_sieveBox.mp hu1 i), by rwa [hsub u hum],
      by rwa [hsub u hum]⟩
  · intro v hv
    simp only [mem_filter, Fintype.mem_piFinset] at hv
    obtain ⟨hv1, hsq, hcop⟩ := hv
    simp only [mem_filter]
    refine ⟨mem_sieveBox.mpr fun i => ?_, hext_m v, by rwa [hext_prod],
      by rwa [hext_prod]⟩
    by_cases hi : i = m
    · rw [hi, hext_m]
      exact ⟨le_rfl, hM⟩
    · have := hext_val v ⟨i, hi⟩
      simp only at this
      rw [this]
      exact mem_Icc.mp (hv1 _)
  · intro u hu
    have hum := (mem_filter.mp hu).2.1
    funext i
    simp only [hext]
    split_ifs with hi
    · rw [hi, hum]
    · rfl
  · intro v _
    funext i
    exact hext_val v i
  · intro u _
    rfl

/-- If `u_m = 1`, all `uᵢ ≥ 1` and `F_m(log u / L) ≠ 0` (restricted to the coordinates `i ≠ m`),
then `∏ uᵢ ≤ ⌊e^L⌋`: the marginal vanishes as soon as the remaining coordinates sum to `1`. -/
theorem prod_le_of_maynardMarginal_ne_zero (hF : MaynardSieve.IsSmoothMaynardProfile k F)
    {m : Fin k} {L : ℝ} (hL : 0 < L) {u : Fin k → ℕ} (hu : ∀ i, 1 ≤ u i) (hum : u m = 1)
    (h : maynardMarginal m F (fun i => Real.log (u i) / L) ≠ 0) :
    ∏ i, u i ≤ ⌊Real.exp L⌋₊ := by
  obtain ⟨η, hη, hmargin⟩ := IsSmoothMaynardProfile.exists_maynardMarginal_margin hF m
  have hs := (hmargin _ h).2
  have hpos : ∀ i, (0 : ℝ) < u i := fun i => by exact_mod_cast hu i
  have hsum : ∑ i : {i // i ≠ m}, Real.log (u i) / L = Real.log (∏ i, (u i : ℝ)) / L := by
    rw [Real.log_prod (fun i _ => (hpos i).ne'), sum_div,
      ← sum_subtype (univ.erase m) (fun x => by simp) (fun i => Real.log (u i) / L)]
    exact sum_erase _ (by rw [hum]; simp)
  rw [hsum] at hs
  have hlog : Real.log (∏ i, (u i : ℝ)) < L := by
    have : Real.log (∏ i, (u i : ℝ)) / L < 1 := by linarith
    rwa [div_lt_one hL] at this
  have hp : 0 < ∏ i, (u i : ℝ) := prod_pos fun i _ => hpos i
  have : ((∏ i, u i : ℕ) : ℝ) ≤ Real.exp L := by
    push_cast
    rw [← Real.exp_log hp]
    exact (Real.exp_lt_exp.mpr hlog).le
  exact Nat.le_floor this

private theorem sieveG_prime' {p : ℕ} (hp : p.Prime) : sieveG p = (p : ℝ) - 2 := by
  rw [sieveG, Nat.Prime.primeFactors hp, prod_singleton]

private theorem sieveG_div_totient_sq_nonneg (n : ℕ) :
    0 ≤ sieveG n / (n.totient : ℝ) ^ 2 :=
  div_nonneg (prod_nonneg fun p hp => by
    have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith) (sq_nonneg _)

/-- **The main sum of `S₂`.** Let `F` be a smooth Maynard profile, `m : Fin k`, `W(N) ≥ 1` even
and divisible by every prime `p ≤ D(N)` with `D(N) → ∞`, `L(N) > 0`, and suppose
`(W/φ(W)) (1 + ∑_{p ∣ W} log p / p) / ((φ(W)/W) L) → 0`. With `M = ⌊e^L⌋`,
`∑_u ∏_{i ≠ m} (g(uᵢ)/φ(uᵢ)²) F_m(log u / L)²` over `u ∈ [1, M]^k` with `u_m = 1` and `∏ uᵢ`
squarefree and coprime to `W`, divided by `((φ(W)/W) L)^{k-1}`, tends to `J_k^{(m)}(F)`
(Maynard, *Small gaps between primes*, arXiv:1311.4600v3, Lemma 6.3). -/
theorem tendsto_sum_prod_maynardMarginal_sq_div (hF : MaynardSieve.IsSmoothMaynardProfile k F)
    (m : Fin k) {W D : ℕ → ℕ} {L : ℕ → ℝ} (hW : ∀ N, 1 ≤ W N) (h2W : ∀ N, 2 ∣ W N)
    (hWD : ∀ N p, p.Prime → p ≤ D N → p ∣ W N) (hD : Tendsto D atTop atTop)
    (hL : ∀ N, 0 < L N)
    (hE0 : Tendsto (fun N => (W N : ℝ) / (W N).totient *
        (1 + ∑ p ∈ (W N).primeFactors, Real.log p / p) /
          (((W N).totient : ℝ) / W N * L N)) atTop (𝓝 0)) :
    Tendsto (fun N =>
      (∑ u ∈ sieveBox k ⌊Real.exp (L N)⌋₊ with
          u m = 1 ∧ Squarefree (∏ i, u i) ∧ Nat.Coprime (∏ i, u i) (W N),
        (∏ i ∈ univ.erase m, sieveG (u i) / ((u i).totient : ℝ) ^ 2) *
          maynardMarginal m F (fun i => Real.log (u i) / L N) ^ 2) /
        (((W N).totient : ℝ) / W N * L N) ^ (k - 1)) atTop (𝓝 (maynardJ k m F)) := by
  set ι := {i // i ≠ m}
  have hcard : Fintype.card ι = k - 1 := by simp [ι]
  obtain ⟨Cg, hCg⟩ := abs_sum_moebius_sq_mul_prod_div_totient_sq_sub_le
  obtain ⟨CFm, hCFm⟩ := IsSmoothMaynardProfile.exists_abs_maynardMarginal_le hF m
  set fg : ℕ → ℝ := fun u => sieveG u / (u.totient : ℝ) ^ 2 with hfgdef
  have hfg0 : ∀ n, 0 ≤ fg n := sieveG_div_totient_sq_nonneg
  have hfgmul : ∀ a b, Nat.Coprime a b → fg (a * b) = fg a * fg b := fun a b hab =>
    sieveG_div_totient_sq_mul hab
  set M : ℕ → ℕ := fun N => ⌊Real.exp (L N)⌋₊ with hMdef
  set c : ℕ → ℝ := fun N => ((W N).totient : ℝ) / W N with hcdef
  set D' : ℕ → ℝ := fun N => max 2 (D N : ℝ) with hD'def
  set E : ℕ → ℝ := fun N => |Cg| * c N * L N / D' N +
    |Cg| * ((W N : ℝ) / (W N).totient * (1 + ∑ p ∈ (W N).primeFactors, Real.log p / p))
    with hEdef
  set a : ℕ → ℕ → ℝ := fun N => sfWeight (W N) fg with hadef
  set G : (ι → ℝ) → ℝ := fun s => maynardMarginal m F s ^ 2 with hGdef
  have hc : ∀ N, 0 < c N := fun N => div_pos
    (by exact_mod_cast Nat.totient_pos.mpr (hW N)) (by exact_mod_cast hW N)
  have ha0 : ∀ N n, 0 ≤ a N n := fun N n => sfWeight_nonneg hfg0 n
  have hD'2 : ∀ N, 2 ≤ D' N := fun N => le_max_left _ _
  have hSW0 : ∀ N, 0 ≤ ∑ p ∈ (W N).primeFactors, Real.log p / p := fun N =>
    sum_nonneg fun p _ => div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
  have hWW0 : ∀ N, 0 ≤ (W N : ℝ) / (W N).totient := fun N => by positivity
  have hA : ∀ N, ∀ x : ℝ, 1 ≤ x → x ≤ Real.exp (1 * L N) →
      |(∑ u ∈ Icc 1 ⌊x⌋₊, a N u) - c N * Real.log x| ≤ E N := by
    intro N x hx hxL
    have hMD : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ D' N → p ∣ W N := by
      intro p hp hpD
      rcases le_or_gt p (D N) with h | h
      · exact hWD N p hp h
      · have hpD' : (p : ℝ) ≤ 2 := by
          rcases max_cases (2 : ℝ) (D N) with ⟨h1, _⟩ | ⟨h1, h2⟩
          · rw [hD'def] at hpD
            simp only at hpD
            rwa [h1] at hpD
          · exfalso
            rw [hD'def] at hpD
            simp only at hpD
            rw [h1] at hpD
            have : (D N : ℝ) < p := by exact_mod_cast h
            linarith
        have : p = 2 := le_antisymm (by exact_mod_cast hpD') hp.two_le
        rw [this]
        exact h2W N
    have h := hCg (W N) (hW N) (D' N) (hD'2 N) hMD x hx
    have hsum : ∑ u ∈ Icc 1 ⌊x⌋₊, a N u = ∑ u ∈ Icc 1 ⌊x⌋₊ with u.Coprime (W N),
        ((ArithmeticFunction.moebius u : ℤ) : ℝ) ^ 2 *
          (∏ p ∈ u.primeFactors, ((p : ℝ) - 2)) / (u.totient : ℝ) ^ 2 := by
      simp only [hadef]
      rw [sum_sfWeight_eq]
      refine sum_congr rfl fun u _ => ?_
      simp only [hfgdef, sieveG]
      ring
    rw [hsum]
    refine h.trans (add_le_add ?_ ?_)
    · have hlogx : Real.log x ≤ L N := by
        rw [one_mul] at hxL
        have := Real.log_le_log (by linarith) hxL
        rwa [Real.log_exp] at this
      have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx
      have hD'0 : 0 < D' N := by linarith [hD'2 N]
      apply div_le_div_of_nonneg_right _ hD'0.le
      exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) (hc N).le) hlogx hlog0
        (mul_nonneg (abs_nonneg _) (hc N).le)
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_abs_self _)
        (mul_nonneg (hWW0 N) (by linarith [hSW0 N]))
  have hDr : Tendsto (fun N => (D N : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp hD
  have hD'r : Tendsto D' atTop atTop := tendsto_atTop_mono (fun N => le_max_right _ _) hDr
  have hEc : Tendsto (fun N => E N / (c N * L N)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N => |Cg| * (D' N)⁻¹) atTop (𝓝 (|Cg| * 0)) :=
      (tendsto_inv_atTop_zero.comp hD'r).const_mul _
    have h2 := hE0.const_mul |Cg|
    rw [mul_zero] at h1 h2
    have := h1.add h2
    rw [add_zero] at this
    refine this.congr fun N => ?_
    have hcL : c N * L N ≠ 0 := (mul_pos (hc N) (hL N)).ne'
    have hD'0 : D' N ≠ 0 := by linarith [hD'2 N]
    have hc0 : c N ≠ 0 := (hc N).ne'
    have hL0 : L N ≠ 0 := (hL N).ne'
    have h1 : |Cg| * c N * L N / D' N / (c N * L N) = |Cg| * (D' N)⁻¹ := by
      field_simp
    simp only [hEdef]
    rw [add_div, h1]
    ring
  -- the Riemann sum
  have hRS := tendsto_sum_prod_mul_div_pow_of_fintype (ι := ι) (T := 1) zero_le_one
    (IsSmoothMaynardProfile.contDiff_maynardMarginal_sq hF m)
    (fun x ⟨i, hi⟩ => IsSmoothMaynardProfile.maynardMarginal_sq_eq_zero_of_one_le hF hi)
    ha0 hc hL hA hEc
  rw [show (∫ x in Set.Icc (0 : ι → ℝ) (fun _ => 1), maynardMarginal m F x ^ 2) =
    maynardJ k m F from setIntegral_maynardMarginal_sq m F, hcard] at hRS
  simp only [one_mul] at hRS
  -- notation
  set X : ℕ → ℝ := fun N => ∑ u ∈ Fintype.piFinset (fun _ : ι => Icc 1 (M N)),
    (∏ i, a N (u i)) * G (fun i => Real.log (u i) / L N) with hXdef
  set Y : ℕ → ℝ := fun N => ∑ v ∈ Fintype.piFinset (fun _ : ι => Icc 1 (M N)) with
      Squarefree (∏ i, v i) ∧ Nat.Coprime (∏ i, v i) (W N),
    (∏ i, fg (v i)) * G (fun i => Real.log (v i) / L N) with hYdef
  have hM1 : ∀ N, 1 ≤ M N := fun N => Nat.le_floor (by
    have : (1 : ℝ) ≤ Real.exp (L N) := Real.one_le_exp (hL N).le
    exact_mod_cast this)
  have hgoal : ∀ N,
      ∑ u ∈ sieveBox k ⌊Real.exp (L N)⌋₊ with
          u m = 1 ∧ Squarefree (∏ i, u i) ∧ Nat.Coprime (∏ i, u i) (W N),
        (∏ i ∈ univ.erase m, sieveG (u i) / ((u i).totient : ℝ) ^ 2) *
          maynardMarginal m F (fun i => Real.log (u i) / L N) ^ 2 = Y N := by
    intro N
    have := sum_filter_eq_one_eq_sum_subtype (hM1 N) m (W N)
      (fun v => (∏ i, fg (v i)) * G (fun i => Real.log (v i) / L N))
    refine (sum_congr rfl fun u _ => ?_).trans this
    rw [prod_subtype (p := (· ≠ m)) (univ.erase m) (fun x => by simp)
      (fun i => sieveG (u i) / ((u i).totient : ℝ) ^ 2)]
  -- bounds for the removal of the coprimality
  set A : ℕ → ℝ := fun N => ∑ v ∈ Icc 1 (M N), a N v with hAdef
  have hA0 : ∀ N, 0 ≤ A N := fun N => sum_nonneg fun v _ => ha0 N v
  have hAle : ∀ N, A N ≤ c N * L N + E N := by
    intro N
    have hM1' : (1 : ℝ) ≤ M N := by exact_mod_cast hM1 N
    have hMle : (M N : ℝ) ≤ Real.exp (1 * L N) := by
      rw [one_mul]
      exact Nat.floor_le (Real.exp_pos _).le
    have h := hA N (M N) hM1' hMle
    rw [Nat.floor_natCast] at h
    have hlog : Real.log (M N) ≤ L N := by
      rw [one_mul] at hMle
      have := Real.log_le_log (by linarith) hMle
      rwa [Real.log_exp] at this
    have : A N - c N * Real.log (M N) ≤ E N := (le_abs_self _).trans h
    nlinarith [(hc N).le]
  have hcLE : ∀ N, 0 ≤ c N * L N + E N := fun N => (hA0 N).trans (hAle N)
  have hP : ∀ N, (1 : ℝ) ≤ D N → ∑ p ∈ Icc 1 (M N) with p.Prime ∧ D N < p, fg p ^ 2 ≤
      4 * Real.exp 4 / D N := by
    intro N hN
    refine le_trans (sum_le_sum fun p hp => ?_) (sum_moebius_sq_div_totient_sq_le_of_lt hN
      (S := (Icc 1 (M N)).filter fun p => p.Prime ∧ D N < p) ?_)
    · have hpp := (mem_filter.mp hp).2.1
      rw [ArithmeticFunction.moebius_apply_prime hpp, Nat.totient_prime hpp,
        Nat.cast_sub hpp.one_le]
      simp only [hfgdef, sieveG_prime' hpp, Nat.totient_prime hpp, Nat.cast_sub hpp.one_le]
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
      have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      push_cast
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have : ((p : ℝ) - 2) ^ 2 ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
      nlinarith [pow_pos h1 2, pow_pos h1 4]
    · intro p hp
      obtain ⟨-, hpp, hDp⟩ := mem_filter.mp hp
      refine ⟨hpp.two_le, fun q hq => ?_⟩
      rw [Nat.Prime.primeFactors hpp, mem_singleton] at hq
      subst hq
      exact_mod_cast hDp
  have hXY : ∀ N, (1 : ℝ) ≤ D N → |X N - Y N| ≤
      CFm ^ 2 * (((k - 1 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ)) * (4 * Real.exp 4 / D N) *
        (c N * L N + E N) ^ (k - 1) := by
    intro N hN
    have h := abs_sum_prod_sfWeight_sub_le_of_fintype (ι := ι) (M := M N) (hWD N) fg hfg0
      hfgmul (fun v => G (fun i => Real.log (v i) / L N)) (CFm ^ 2)
      (fun v => by
        simp only [hGdef]
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hCFm _) 2)
    rw [hcard] at h
    refine h.trans ?_
    have hAa : (∑ v ∈ Icc 1 (M N), sfWeight (W N) fg v) ^ (k - 1) ≤
        (c N * L N + E N) ^ (k - 1) := pow_le_pow_left₀ (hA0 N) (hAle N) _
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hP N hN) (by positivity)) hAa
      (pow_nonneg (hA0 N) _) (by positivity)
  -- conclude
  have hDev : ∀ᶠ N in atTop, (1 : ℝ) ≤ D N := by
    filter_upwards [hD.eventually_ge_atTop 1] with N hN
    exact_mod_cast hN
  set K : ℝ := CFm ^ 2 * (((k - 1 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ)) * (4 * Real.exp 4) with hK
  have hdiff : ∀ᶠ N in atTop, |X N / (c N * L N) ^ (k - 1) - Y N / (c N * L N) ^ (k - 1)| ≤
      K * (1 / (D N : ℝ)) * (1 + E N / (c N * L N)) ^ (k - 1) := by
    filter_upwards [hDev] with N hN
    have hcL : 0 < c N * L N := mul_pos (hc N) (hL N)
    have hpow : (c N * L N + E N) ^ (k - 1) =
        (c N * L N) ^ (k - 1) * (1 + E N / (c N * L N)) ^ (k - 1) := by
      rw [← mul_pow]
      congr 1
      rw [mul_add, mul_one, mul_div_cancel₀ _ hcL.ne']
    rw [← sub_div, abs_div, abs_of_pos (pow_pos hcL _), div_le_iff₀ (pow_pos hcL _)]
    refine (hXY N hN).trans (le_of_eq ?_)
    rw [hpow, hK]
    ring
  have hlim0 : Tendsto (fun N => K * (1 / (D N : ℝ)) * (1 + E N / (c N * L N)) ^ (k - 1))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun N => 1 / (D N : ℝ)) atTop (𝓝 0) := by
      simpa [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hDr
    have h2 : Tendsto (fun N => (1 + E N / (c N * L N)) ^ (k - 1)) atTop
        (𝓝 ((1 + 0) ^ (k - 1))) := (tendsto_const_nhds.add hEc).pow _
    simpa using (h1.const_mul K).mul h2
  have hfin : Tendsto (fun N => X N / (c N * L N) ^ (k - 1) - Y N / (c N * L N) ^ (k - 1))
      atTop (𝓝 0) :=
    squeeze_zero_norm' (by simpa [Real.norm_eq_abs] using hdiff) hlim0
  have := hRS.sub hfin
  rw [sub_zero] at this
  refine this.congr' (Eventually.of_forall fun N => ?_)
  change X N / (c N * L N) ^ (k - 1) - (X N / (c N * L N) ^ (k - 1) -
    Y N / (c N * L N) ^ (k - 1)) = _
  dsimp only
  rw [hgoal N]
  ring

end MathlibExt.NumberTheory.MaynardSieve

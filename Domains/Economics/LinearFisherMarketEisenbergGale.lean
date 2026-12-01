/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.LinearFisherMarket
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-! # Eisenberg–Gale optima are equilibria (necessity)

Let `x` be an optimal solution of the Eisenberg–Gale program of a linear Fisher market. Varying
`x` in the direction that moves a small amount of good `j` from buyer `i'` to buyer `i` (or, when
good `j` is not fully sold, that simply gives a small amount to buyer `i`) and differentiating the
objective `∑ i, budget i * log (utility i ⬝ᵥ x i)` gives comparison rates between buyers. With
the prices `p j = max_i (budget i * utility i j / (utility i ⬝ᵥ x i))`, the allocation and these
prices satisfy the three equilibrium conditions, hence form an equilibrium. This is the necessity
half of the Eisenberg–Gale theorem: every optimum of the program is an equilibrium allocation.

## Main results

* `LinearFisherMarket.IsEisenbergGaleOptimal.exists_price_ratio_le`: the marginal-rate
  comparisons at an optimum.
* `LinearFisherMarket.IsEisenbergGaleOptimal.exists_satisfiesEquilibriumConditions`: prices
  satisfying the equilibrium conditions exist.
* `LinearFisherMarket.IsEisenbergGaleOptimal.exists_isEquilibrium`: an optimum is an
  equilibrium allocation.

## References

* E. Eisenberg and D. Gale, "Consensus of subjective probabilities: the pari-mutuel method",
  *Ann. Math. Statist.* 30 (1959), 165–168.
* D. Chakrabarty, N. R. Devanur and V. V. Vazirani, *Rationality and strongly polynomial
  solvability of Eisenberg–Gale markets with two agents*, §2.1: the convex program (4), the
  equilibrium conditions (1)–(3) and Theorem 2.1. The numbering "§2.1" and "(1)–(4)" refers
  to the authors' preprint (www-dev.ics.uci.edu EG2.pdf); the journal version is SIAM J.
  Discrete Math. 24(3) (2010), 1117–1136, doi:10.1137/070693072.
* V. V. Vazirani, "Combinatorial algorithms for market equilibria", Chapter 5 of
  *Algorithmic Game Theory*, edited by N. Nisan, T. Roughgarden, É. Tardos and V. V.
  Vazirani, Cambridge University Press, 2007, §5.2: optima of the Eisenberg–Gale program
  (5.1) are market equilibria, via the Karush–Kuhn–Tucker conditions (Theorem 5.1).
-/

namespace MathlibExt.Economics

open Matrix

namespace LinearFisherMarket

variable {B G : Type*} [Fintype B] [Fintype G]
  {M : LinearFisherMarket B G}

private theorem hasDerivAt_nonpos_of_eventually_le {f : ℝ → ℝ} {f' : ℝ}
    {δ : ℝ} (hderiv : HasDerivAt f f' 0) (hδ : 0 < δ)
    (hle : ∀ ε ∈ Set.Ioc (0 : ℝ) δ, f ε ≤ f 0) : f' ≤ 0 := by
  have hlim : Filter.Tendsto (fun t : ℝ => t⁻¹ • (f (0 + t) - f 0))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds f') :=
    hderiv.tendsto_slope_zero_right
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      t⁻¹ • (f (0 + t) - f 0) ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin, Ioc_mem_nhdsGT hδ] with t htgt htIoc
    have ht0 : (0 : ℝ) < t := htgt
    have hft : f t ≤ f 0 := hle t htIoc
    rw [zero_add, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (inv_pos.mpr ht0))
      (sub_nonpos.mpr hft)
  exact le_of_tendsto hlim hev

private theorem hasDerivAt_budget_log_add (c u v : ℝ) (hu : u ≠ 0) :
    HasDerivAt (fun ε : ℝ => c * Real.log (u + ε * v)) (c * (v / u)) 0 := by
  have h1 : HasDerivAt (fun ε : ℝ => ε * v) (1 * v) 0 :=
    (hasDerivAt_id 0).mul_const v
  have h2 : HasDerivAt (fun ε : ℝ => u + ε * v) (0 + 1 * v) 0 :=
    (hasDerivAt_const 0 u).add h1
  have h3 : HasDerivAt (fun ε : ℝ => Real.log (u + ε * v))
      ((0 + 1 * v) / (u + 0 * v)) 0 :=
    h2.log (by simpa using hu)
  have h4 : HasDerivAt (fun ε : ℝ => c * Real.log (u + ε * v))
      (c * ((0 + 1 * v) / (u + 0 * v))) 0 :=
    HasDerivAt.const_mul c h3
  have e : c * ((0 + 1 * v) / (u + 0 * v)) = c * (v / u) := by
    rw [show (0 : ℝ) + 1 * v = v by ring, show u + 0 * v = u by ring]
  rwa [e] at h4

private theorem hasDerivAt_budget_log_sub (c u v : ℝ) (hu : u ≠ 0) :
    HasDerivAt (fun ε : ℝ => c * Real.log (u - ε * v)) (-(c * (v / u))) 0 := by
  have h1 : HasDerivAt (fun ε : ℝ => ε * v) (1 * v) 0 :=
    (hasDerivAt_id 0).mul_const v
  have h2 : HasDerivAt (fun ε : ℝ => u - ε * v) (0 - 1 * v) 0 :=
    (hasDerivAt_const 0 u).sub h1
  have h3 : HasDerivAt (fun ε : ℝ => Real.log (u - ε * v))
      ((0 - 1 * v) / (u - 0 * v)) 0 :=
    h2.log (by simpa using hu)
  have h4 : HasDerivAt (fun ε : ℝ => c * Real.log (u - ε * v))
      (c * ((0 - 1 * v) / (u - 0 * v))) 0 :=
    HasDerivAt.const_mul c h3
  have e : c * ((0 - 1 * v) / (u - 0 * v)) = -(c * (v / u)) := by
    rw [show (0 : ℝ) - 1 * v = -v by ring, show u - 0 * v = u by ring]
    ring
  rwa [e] at h4

private theorem transfer_rate_le {x : B → G → ℝ}
    (hx : M.IsEisenbergGaleOptimal x) {i i' : B} {j : G}
    (hxj : 0 < x i' j) :
    M.budget i * M.utility i j / (M.utility i ⬝ᵥ x i)
      ≤ M.budget i' * M.utility i' j / (M.utility i' ⬝ᵥ x i') := by
  classical
  by_cases hii : i = i'
  · subst hii
    exact le_refl _
  obtain ⟨⟨hnn, hsupply⟩, hpos, hopt⟩ := hx
  have hui : 0 < M.utility i ⬝ᵥ x i := hpos i
  have hui' : 0 < M.utility i' ⬝ᵥ x i' := hpos i'
  set δ : ℝ := min (x i' j)
    (M.utility i' ⬝ᵥ x i' / (M.utility i' j + 1)) with hδdef
  have hδpos : 0 < δ := by
    rw [hδdef]
    exact lt_min hxj (div_pos hui'
      (add_pos_of_nonneg_of_pos (M.utility_nonneg i' j) zero_lt_one))
  set y : ℝ → B → G → ℝ := fun ε => Function.update
    (Function.update x i (x i + ε • Pi.single j 1)) i'
    (x i' - ε • Pi.single j 1) with hydef
  have hyi : ∀ ε : ℝ, y ε i = x i + ε • Pi.single j 1 := by
    intro ε
    simp only [hydef]
    rw [Function.update_of_ne (fun h : i = i' => hii h),
      Function.update_self]
  have hyi' : ∀ ε : ℝ, y ε i' = x i' - ε • Pi.single j 1 := by
    intro ε
    simp only [hydef]
    rw [Function.update_self]
  have hyo : ∀ (ε : ℝ) (i'' : B), i'' ≠ i → i'' ≠ i' →
      y ε i'' = x i'' := by
    intro ε i'' hi hi'
    simp only [hydef]
    rw [Function.update_of_ne hi', Function.update_of_ne hi]
  have hUi : ∀ ε : ℝ, M.utility i ⬝ᵥ y ε i
      = M.utility i ⬝ᵥ x i + ε * M.utility i j := by
    intro ε
    rw [hyi ε, dotProduct_add, dotProduct_smul, dotProduct_single,
      smul_eq_mul, mul_one]
  have hUi' : ∀ ε : ℝ, M.utility i' ⬝ᵥ y ε i'
      = M.utility i' ⬝ᵥ x i' - ε * M.utility i' j := by
    intro ε
    rw [hyi' ε, dotProduct_sub, dotProduct_smul, dotProduct_single,
      smul_eq_mul, mul_one]
  have hUo : ∀ (ε : ℝ) (i'' : B), i'' ≠ i → i'' ≠ i' →
      M.utility i'' ⬝ᵥ y ε i'' = M.utility i'' ⬝ᵥ x i'' := by
    intro ε i'' hi hi'
    rw [hyo ε i'' hi hi']
  have hsingle : (0 : G → ℝ) ≤ Pi.single j 1 :=
    Pi.single_nonneg.mpr zero_le_one
  have hfeas : ∀ ε ∈ Set.Ioc (0 : ℝ) δ, IsFeasible (y ε) := by
    intro ε hε
    obtain ⟨hε0, hεδ⟩ := Set.mem_Ioc.mp hε
    have hεδxj : ε ≤ x i' j :=
      le_trans hεδ (by rw [hδdef]; exact min_le_left _ _)
    constructor
    · intro i'' k
      by_cases hii'' : i'' = i
      · rw [hii'']
        rw [hyi ε, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg (hnn i k)
          (mul_nonneg hε0.le (hsingle k))
      · by_cases hii''' : i'' = i'
        · rw [hii''']
          rw [hyi' ε, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          by_cases hkj : k = j
          · rw [hkj]
            rw [Pi.single_eq_same, mul_one]
            exact sub_nonneg.mpr hεδxj
          · rw [Pi.single_eq_of_ne hkj, mul_zero, sub_zero]
            exact hnn i' k
        · rw [hyo ε i'' hii'' hii''']
          exact hnn i'' k
    · intro k
      have hsum : ∑ i'' : B, y ε i'' k = ∑ i'' : B, x i'' k := by
        have e1 : ∑ i'' : B, y ε i'' k = y ε i k + (y ε i' k +
            ∑ i'' ∈ (Finset.univ.erase i).erase i', y ε i'' k) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ _
              (Finset.mem_erase.mpr ⟨Ne.symm hii, Finset.mem_univ i'⟩)]
        have e2 : ∑ i'' : B, x i'' k = x i k + (x i' k +
            ∑ i'' ∈ (Finset.univ.erase i).erase i', x i'' k) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ _
              (Finset.mem_erase.mpr ⟨Ne.symm hii, Finset.mem_univ i'⟩)]
        have hpair : y ε i k + y ε i' k = x i k + x i' k := by
          rw [hyi ε, hyi' ε, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
            smul_eq_mul]
          ring
        have herase : ∑ i'' ∈ (Finset.univ.erase i).erase i', y ε i'' k
            = ∑ i'' ∈ (Finset.univ.erase i).erase i', x i'' k := by
          apply Finset.sum_congr rfl
          intro i'' hi''
          obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hi''
          obtain ⟨h1', -⟩ := Finset.mem_erase.mp h2
          rw [hyo ε i'' h1' h1]
        rw [e1, e2, herase]
        linear_combination hpair
      rw [hsum]
      exact hsupply k
  have hpos' : ∀ ε ∈ Set.Ioc (0 : ℝ) δ, ∀ i'' : B,
      0 < M.utility i'' ⬝ᵥ y ε i'' := by
    intro ε hε i''
    obtain ⟨hε0, hεδ⟩ := Set.mem_Ioc.mp hε
    by_cases hii'' : i'' = i
    · rw [hii'']
      rw [hUi ε]
      have hnn' : 0 ≤ ε * M.utility i j :=
        mul_nonneg hε0.le (M.utility_nonneg i j)
      linarith [hui, hnn']
    · by_cases hii''' : i'' = i'
      · rw [hii''']
        rw [hUi' ε]
        have hεδ' : ε ≤ M.utility i' ⬝ᵥ x i' / (M.utility i' j + 1) :=
          le_trans hεδ (by rw [hδdef]; exact min_le_right _ _)
        have hv1 : (0 : ℝ) < M.utility i' j + 1 :=
          add_pos_of_nonneg_of_pos (M.utility_nonneg i' j) zero_lt_one
        have h1 : ε * M.utility i' j
            ≤ (M.utility i' ⬝ᵥ x i' / (M.utility i' j + 1))
              * M.utility i' j :=
          mul_le_mul_of_nonneg_right hεδ' (M.utility_nonneg i' j)
        have h2 : (M.utility i' ⬝ᵥ x i' / (M.utility i' j + 1))
            * M.utility i' j < M.utility i' ⬝ᵥ x i' := by
          have hfrac : M.utility i' j / (M.utility i' j + 1) < 1 := by
            rw [div_lt_one hv1]
            exact lt_add_one _
          have hlt := mul_lt_mul_of_pos_left hfrac hui'
          rw [mul_one] at hlt
          have heq : (M.utility i' ⬝ᵥ x i' / (M.utility i' j + 1))
              * M.utility i' j = M.utility i' ⬝ᵥ x i'
              * (M.utility i' j / (M.utility i' j + 1)) := by
            ring
          rwa [heq]
        linarith [h1, h2]
      · rw [hUo ε i'' hii'' hii''']
        exact hpos i''
  set f : ℝ → ℝ := fun ε => M.eisenbergGaleObjective (y ε) with hfdef
  have hy0 : y 0 = x := by
    have e1 : x i + (0 : ℝ) • Pi.single j (1 : ℝ) = x i := by simp
    have e2 : x i' - (0 : ℝ) • Pi.single j (1 : ℝ) = x i' := by simp
    simp only [hydef]
    rw [e1, e2, Function.update_eq_self, Function.update_eq_self]
  have hf0 : f 0 = M.eisenbergGaleObjective x := by
    simp only [hfdef]
    rw [hy0]
  have hle : ∀ ε ∈ Set.Ioc (0 : ℝ) δ, f ε ≤ f 0 := by
    intro ε hε
    rw [hf0]
    simp only [hfdef]
    exact hopt _ (hfeas ε hε) (hpos' ε hε)
  have hderiv : HasDerivAt f
      (M.budget i * M.utility i j / (M.utility i ⬝ᵥ x i)
        - M.budget i' * M.utility i' j / (M.utility i' ⬝ᵥ x i')) 0 := by
    set A' : B → ℝ := Function.update
      (Function.update (fun _ => (0 : ℝ)) i
        (M.budget i * (M.utility i j / (M.utility i ⬝ᵥ x i)))) i'
      (-(M.budget i' * (M.utility i' j / (M.utility i' ⬝ᵥ x i')))) with hA'def
    have hA'i : A' i
        = M.budget i * (M.utility i j / (M.utility i ⬝ᵥ x i)) := by
      simp only [hA'def]
      rw [Function.update_of_ne (fun h : i = i' => hii h),
        Function.update_self]
    have hA'i' : A' i'
        = -(M.budget i' * (M.utility i' j / (M.utility i' ⬝ᵥ x i'))) := by
      simp only [hA'def]
      rw [Function.update_self]
    have hA'o : ∀ i'' : B, i'' ≠ i → i'' ≠ i' → A' i'' = 0 := by
      intro i'' hi hi'
      simp only [hA'def]
      rw [Function.update_of_ne hi', Function.update_of_ne hi]
    have hA : ∀ i'' : B, i'' ∈ Finset.univ →
        HasDerivAt
          (fun ε : ℝ => M.budget i'' * Real.log (M.utility i'' ⬝ᵥ y ε i''))
          (A' i'') 0 := by
      intro i'' _
      by_cases hii'' : i'' = i
      · rw [hii'']
        rw [hA'i]
        have hbase := hasDerivAt_budget_log_add (M.budget i)
          (M.utility i ⬝ᵥ x i) (M.utility i j) (ne_of_gt hui)
        refine hbase.congr_of_eventuallyEq ?_
        filter_upwards with ε
        show M.budget i * Real.log (M.utility i ⬝ᵥ y ε i)
          = M.budget i * Real.log (M.utility i ⬝ᵥ x i + ε * M.utility i j)
        rw [hUi ε]
      · by_cases hii''' : i'' = i'
        · rw [hii''']
          rw [hA'i']
          have hbase := hasDerivAt_budget_log_sub (M.budget i')
            (M.utility i' ⬝ᵥ x i') (M.utility i' j) (ne_of_gt hui')
          refine hbase.congr_of_eventuallyEq ?_
          filter_upwards with ε
          show M.budget i' * Real.log (M.utility i' ⬝ᵥ y ε i')
            = M.budget i' * Real.log
              (M.utility i' ⬝ᵥ x i' - ε * M.utility i' j)
          rw [hUi' ε]
        · rw [hA'o i'' hii'' hii''']
          have hconst : HasDerivAt (fun _ : ℝ =>
              M.budget i'' * Real.log (M.utility i'' ⬝ᵥ x i'')) 0 0 :=
            hasDerivAt_const 0 _
          refine hconst.congr_of_eventuallyEq ?_
          filter_upwards with ε
          show M.budget i'' * Real.log (M.utility i'' ⬝ᵥ y ε i'')
            = M.budget i'' * Real.log (M.utility i'' ⬝ᵥ x i'')
          rw [hUo ε i'' hii'' hii''']
    have hsum := HasDerivAt.fun_sum hA
    have hsumA : ∑ i'' ∈ Finset.univ, A' i'' =
        M.budget i * M.utility i j / (M.utility i ⬝ᵥ x i)
          - M.budget i' * M.utility i' j / (M.utility i' ⬝ᵥ x i') := by
      have e1 : ∑ i'' ∈ Finset.univ, A' i'' = A' i +
          (A' i' + ∑ i'' ∈ (Finset.univ.erase i).erase i', A' i'') := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _
            (Finset.mem_erase.mpr ⟨Ne.symm hii, Finset.mem_univ i'⟩)]
      have e0 : ∑ i'' ∈ (Finset.univ.erase i).erase i', A' i'' = 0 := by
        apply Finset.sum_eq_zero
        intro i'' hi''
        obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hi''
        obtain ⟨h1', -⟩ := Finset.mem_erase.mp h2
        exact hA'o i'' h1' h1
      rw [e1, e0, hA'i, hA'i']
      ring
    rw [hsumA] at hsum
    refine hsum.congr_of_eventuallyEq ?_
    filter_upwards with ε
    simp only [hfdef]
    rfl
  have hnonpos := hasDerivAt_nonpos_of_eventually_le hderiv hδpos hle
  exact sub_nonpos.mp hnonpos

private theorem increase_rate_le {x : B → G → ℝ}
    (hx : M.IsEisenbergGaleOptimal x) {i : B} {j : G}
    (hlt : ∑ i' : B, x i' j < 1) :
    M.budget i * M.utility i j / (M.utility i ⬝ᵥ x i) ≤ 0 := by
  classical
  obtain ⟨⟨hnn, hsupply⟩, hpos, hopt⟩ := hx
  have hui : 0 < M.utility i ⬝ᵥ x i := hpos i
  set δ : ℝ := 1 - ∑ i' : B, x i' j with hδdef
  have hδpos : 0 < δ := by
    rw [hδdef]
    exact sub_pos.mpr hlt
  set y : ℝ → B → G → ℝ := fun ε =>
    Function.update x i (x i + ε • Pi.single j 1) with hydef
  have hyi : ∀ ε : ℝ, y ε i = x i + ε • Pi.single j 1 := by
    intro ε
    simp only [hydef]
    rw [Function.update_self]
  have hyo : ∀ (ε : ℝ) (i'' : B), i'' ≠ i → y ε i'' = x i'' := by
    intro ε i'' hi
    simp only [hydef]
    rw [Function.update_of_ne hi]
  have hUi : ∀ ε : ℝ, M.utility i ⬝ᵥ y ε i
      = M.utility i ⬝ᵥ x i + ε * M.utility i j := by
    intro ε
    rw [hyi ε, dotProduct_add, dotProduct_smul, dotProduct_single,
      smul_eq_mul, mul_one]
  have hUo : ∀ (ε : ℝ) (i'' : B), i'' ≠ i →
      M.utility i'' ⬝ᵥ y ε i'' = M.utility i'' ⬝ᵥ x i'' := by
    intro ε i'' hi
    rw [hyo ε i'' hi]
  have hsingle : (0 : G → ℝ) ≤ Pi.single j 1 :=
    Pi.single_nonneg.mpr zero_le_one
  have hfeas : ∀ ε ∈ Set.Ioc (0 : ℝ) δ, IsFeasible (y ε) := by
    intro ε hε
    obtain ⟨hε0, hεδ⟩ := Set.mem_Ioc.mp hε
    constructor
    · intro i'' k
      by_cases hii'' : i'' = i
      · rw [hii'']
        rw [hyi ε, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg (hnn i k)
          (mul_nonneg hε0.le (hsingle k))
      · rw [hyo ε i'' hii'']
        exact hnn i'' k
    · intro k
      by_cases hkj : k = j
      · rw [hkj]
        have hsum : ∑ i'' : B, y ε i'' j = ∑ i'' : B, x i'' j + ε := by
          have e1 : ∑ i'' : B, y ε i'' j = y ε i j +
              ∑ i'' ∈ Finset.univ.erase i, y ε i'' j := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          have e2 : ∑ i'' : B, x i'' j = x i j +
              ∑ i'' ∈ Finset.univ.erase i, x i'' j := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          have herase : ∑ i'' ∈ Finset.univ.erase i, y ε i'' j
              = ∑ i'' ∈ Finset.univ.erase i, x i'' j := by
            apply Finset.sum_congr rfl
            intro i'' hi''
            obtain ⟨h1, -⟩ := Finset.mem_erase.mp hi''
            rw [hyo ε i'' h1]
          have hyij : y ε i j = x i j + ε := by
            rw [hyi ε, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              Pi.single_eq_same, mul_one]
          rw [e1, e2, herase, hyij]
          ring
        rw [hsum]
        have hεδ' : ε ≤ 1 - ∑ i' : B, x i' j := by
          rw [hδdef] at hεδ
          exact hεδ
        linarith [hεδ']
      · have hsum : ∑ i'' : B, y ε i'' k = ∑ i'' : B, x i'' k := by
          apply Finset.sum_congr rfl
          intro i'' _
          by_cases hii'' : i'' = i
          · rw [hii'']
            rw [hyi ε, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              Pi.single_eq_of_ne hkj, mul_zero, add_zero]
          · rw [hyo ε i'' hii'']
        rw [hsum]
        exact hsupply k
  have hpos' : ∀ ε ∈ Set.Ioc (0 : ℝ) δ, ∀ i'' : B,
      0 < M.utility i'' ⬝ᵥ y ε i'' := by
    intro ε hε i''
    obtain ⟨hε0, -⟩ := Set.mem_Ioc.mp hε
    by_cases hii'' : i'' = i
    · rw [hii'']
      rw [hUi ε]
      have hnn' : 0 ≤ ε * M.utility i j :=
        mul_nonneg hε0.le (M.utility_nonneg i j)
      linarith [hui, hnn']
    · rw [hUo ε i'' hii'']
      exact hpos i''
  set f : ℝ → ℝ := fun ε => M.eisenbergGaleObjective (y ε) with hfdef
  have hy0 : y 0 = x := by
    have e1 : x i + (0 : ℝ) • Pi.single j (1 : ℝ) = x i := by simp
    simp only [hydef]
    rw [e1, Function.update_eq_self]
  have hf0 : f 0 = M.eisenbergGaleObjective x := by
    simp only [hfdef]
    rw [hy0]
  have hle : ∀ ε ∈ Set.Ioc (0 : ℝ) δ, f ε ≤ f 0 := by
    intro ε hε
    rw [hf0]
    simp only [hfdef]
    exact hopt _ (hfeas ε hε) (hpos' ε hε)
  have hderiv : HasDerivAt f
      (M.budget i * M.utility i j / (M.utility i ⬝ᵥ x i)) 0 := by
    set A' : B → ℝ := Function.update (fun _ => (0 : ℝ)) i
      (M.budget i * (M.utility i j / (M.utility i ⬝ᵥ x i))) with hA'def
    have hA'i : A' i
        = M.budget i * (M.utility i j / (M.utility i ⬝ᵥ x i)) := by
      simp only [hA'def]
      rw [Function.update_self]
    have hA'o : ∀ i'' : B, i'' ≠ i → A' i'' = 0 := by
      intro i'' hi
      simp only [hA'def]
      rw [Function.update_of_ne hi]
    have hA : ∀ i'' : B, i'' ∈ Finset.univ →
        HasDerivAt
          (fun ε : ℝ => M.budget i'' * Real.log (M.utility i'' ⬝ᵥ y ε i''))
          (A' i'') 0 := by
      intro i'' _
      by_cases hii'' : i'' = i
      · rw [hii'']
        rw [hA'i]
        have hbase := hasDerivAt_budget_log_add (M.budget i)
          (M.utility i ⬝ᵥ x i) (M.utility i j) (ne_of_gt hui)
        refine hbase.congr_of_eventuallyEq ?_
        filter_upwards with ε
        show M.budget i * Real.log (M.utility i ⬝ᵥ y ε i)
          = M.budget i * Real.log (M.utility i ⬝ᵥ x i + ε * M.utility i j)
        rw [hUi ε]
      · rw [hA'o i'' hii'']
        have hconst : HasDerivAt (fun _ : ℝ =>
            M.budget i'' * Real.log (M.utility i'' ⬝ᵥ x i'')) 0 0 :=
          hasDerivAt_const 0 _
        refine hconst.congr_of_eventuallyEq ?_
        filter_upwards with ε
        show M.budget i'' * Real.log (M.utility i'' ⬝ᵥ y ε i'')
          = M.budget i'' * Real.log (M.utility i'' ⬝ᵥ x i'')
        rw [hUo ε i'' hii'']
    have hsum := HasDerivAt.fun_sum hA
    have hsumA : ∑ i'' ∈ Finset.univ, A' i'' =
        M.budget i * M.utility i j / (M.utility i ⬝ᵥ x i) := by
      have e1 : ∑ i'' ∈ Finset.univ, A' i'' = A' i +
          ∑ i'' ∈ Finset.univ.erase i, A' i'' := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have e0 : ∑ i'' ∈ Finset.univ.erase i, A' i'' = 0 := by
        apply Finset.sum_eq_zero
        intro i'' hi''
        obtain ⟨h1, -⟩ := Finset.mem_erase.mp hi''
        exact hA'o i'' h1
      rw [e1, e0, hA'i]
      ring
    rw [hsumA] at hsum
    refine hsum.congr_of_eventuallyEq ?_
    filter_upwards with ε
    simp only [hfdef]
    rfl
  exact hasDerivAt_nonpos_of_eventually_le hderiv hδpos hle

/-- If `x` is an optimal solution of the Eisenberg–Gale program, there are positive prices `p`
with `budget i * utility i j / (utility i ⬝ᵥ x i) ≤ p j` for every buyer `i` and good `j`, with
equality whenever `0 < x i j`, and every good is fully sold: `∑ i, x i j = 1`. -/
theorem IsEisenbergGaleOptimal.exists_price_ratio_le {x : B → G → ℝ}
    (hx : M.IsEisenbergGaleOptimal x) :
    ∃ p : G → ℝ, (∀ j, 0 < p j) ∧
      (∀ i j, M.budget i * M.utility i j / (M.utility i ⬝ᵥ x i) ≤ p j) ∧
      (∀ i j, 0 < x i j → M.budget i * M.utility i j / (M.utility i ⬝ᵥ x i) = p j) ∧
      (∀ j, ∑ i, x i j = 1) := by
  classical
  have hxc := hx
  obtain ⟨⟨hnn, hsupply⟩, hpos, hopt⟩ := hx
  have hfull : ∀ j : G, ∑ i : B, x i j = 1 := by
    intro j
    by_contra hne
    have hlt : ∑ i : B, x i j < 1 := lt_of_le_of_ne (hsupply j) hne
    have hzero : ∀ i : B, M.utility i j = 0 := by
      intro i
      have hr := increase_rate_le (i := i) hxc hlt
      have hc := M.budget_pos i
      have hu := hpos i
      have h2 : M.utility i j ≤ 0 := by
        by_contra hcon
        push Not at hcon
        have hcv : (0 : ℝ) < M.budget i * M.utility i j :=
          mul_pos hc hcon
        have hdiv : (0 : ℝ)
            < M.budget i * M.utility i j / (M.utility i ⬝ᵥ x i) :=
          div_pos hcv hu
        exact absurd hdiv (not_lt_of_ge hr)
      exact le_antisymm h2 (M.utility_nonneg i j)
    obtain ⟨i, hi⟩ := M.exists_valuing_buyer j
    rw [hzero i] at hi
    exact lt_irrefl _ hi
  have hne : ∀ j, (Finset.univ.image fun i =>
      M.budget i * M.utility i j / (M.utility i ⬝ᵥ x i)).Nonempty := fun j =>
    (M.exists_valuing_buyer j).elim fun i _ => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  set p : G → ℝ := fun j => Finset.max'
    (Finset.univ.image
      (fun i => M.budget i * M.utility i j / (M.utility i ⬝ᵥ x i)))
    (hne j) with hpdef
  have hle : ∀ i j,
      M.budget i * M.utility i j / (M.utility i ⬝ᵥ x i) ≤ p j := by
    intro i j
    simp only [hpdef]
    exact Finset.le_max' _ _
      (Finset.mem_image_of_mem
        (fun i => M.budget i * M.utility i j / (M.utility i ⬝ᵥ x i))
        (Finset.mem_univ i))
  have hmem : ∀ j : G, p j ∈ Finset.univ.image
      (fun i => M.budget i * M.utility i j / (M.utility i ⬝ᵥ x i)) := by
    intro j
    simp only [hpdef]
    exact Finset.max'_mem _ _
  refine ⟨p, ?_, hle, ?_, hfull⟩
  · intro j
    obtain ⟨i, hi⟩ := M.exists_valuing_buyer j
    exact lt_of_lt_of_le
      (div_pos (mul_pos (M.budget_pos i) hi) (hpos i)) (hle i j)
  · intro i j hxij
    apply le_antisymm (hle i j)
    obtain ⟨i₀, -, hi₀⟩ := Finset.mem_image.mp (hmem j)
    rw [← hi₀]
    exact transfer_rate_le hxc hxij

/-- An optimal solution `x` of the Eisenberg–Gale program satisfies, for some prices `p`, the
three equilibrium conditions of Chakrabarty, Devanur and Vazirani: every positively priced good
is fully sold, a buyer receives only goods of highest utility-to-price ratio, and every buyer
spends exactly her budget. -/
theorem IsEisenbergGaleOptimal.exists_satisfiesEquilibriumConditions {x : B → G → ℝ}
    (hx : M.IsEisenbergGaleOptimal x) :
    ∃ p : G → ℝ, M.SatisfiesEquilibriumConditions p x := by
  obtain ⟨p, hpos, hle, heq, hfull⟩ := hx.exists_price_ratio_le
  refine ⟨p, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun j => (hpos j).le
  · exact hx.1
  · intro j _
    exact hfull j
  · intro i j hxij k
    have hpj : p j
        = M.budget i * M.utility i j / (M.utility i ⬝ᵥ x i) :=
      (heq i j hxij).symm
    have hrk : M.budget i * M.utility i k / (M.utility i ⬝ᵥ x i)
        ≤ p k := hle i k
    have h1 : M.utility i j
          * (M.budget i * M.utility i k / (M.utility i ⬝ᵥ x i))
        ≤ M.utility i j * p k :=
      mul_le_mul_of_nonneg_left hrk (M.utility_nonneg i j)
    rw [hpj]
    have heq' : M.utility i k
          * (M.budget i * M.utility i j / (M.utility i ⬝ᵥ x i))
        = M.utility i j
          * (M.budget i * M.utility i k / (M.utility i ⬝ᵥ x i)) := by
      ring
    rwa [heq']
  · intro i
    have hu : 0 < M.utility i ⬝ᵥ x i := hx.2.1 i
    have hterm : ∀ j : G, p j * x i j
        = (M.budget i * M.utility i j / (M.utility i ⬝ᵥ x i)) * x i j := by
      intro j
      by_cases hxij : x i j = 0
      · rw [hxij, mul_zero, mul_zero]
      · have hpos' : 0 < x i j := by
          by_contra hcon
          push Not at hcon
          exact hxij (le_antisymm hcon (hx.1.1 i j))
        rw [heq i j hpos']
    unfold dotProduct
    have hsum : ∑ j : G, p j * x i j = ∑ j : G,
          (M.budget i * M.utility i j / (M.utility i ⬝ᵥ x i)) * x i j :=
      Finset.sum_congr rfl (fun j _ => hterm j)
    have hfactor : ∑ j : G,
          (M.budget i * M.utility i j / (M.utility i ⬝ᵥ x i)) * x i j
        = (M.budget i / (M.utility i ⬝ᵥ x i))
          * ∑ j : G, M.utility i j * x i j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hsum, hfactor]
    have hdot : ∑ j : G, M.utility i j * x i j
        = M.utility i ⬝ᵥ x i := rfl
    rw [hdot, div_mul_cancel₀ _ (ne_of_gt hu)]

/-- **Necessity in the Eisenberg–Gale theorem.** An optimal solution of the Eisenberg–Gale
program is an equilibrium allocation. -/
theorem IsEisenbergGaleOptimal.exists_isEquilibrium {x : B → G → ℝ}
    (hx : M.IsEisenbergGaleOptimal x) :
    ∃ p : G → ℝ, M.IsEquilibrium p x := by
  obtain ⟨p, hp⟩ := hx.exists_satisfiesEquilibriumConditions
  exact ⟨p, M.isEquilibrium_iff_satisfiesEquilibriumConditions.mpr hp⟩

end LinearFisherMarket

end MathlibExt.Economics

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Geometric grid design for relative squared rounding error

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, multiplicative approximation, pp. 27–29; Problem 2.11(1), p. 45. Vadhan discusses
multiplicative approximation. The harmonic worst inputs and optimal finite grid for unbiased
rounding are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.RelativeRoundingGridDesign
open Finset

/-- **Relative squared distortion on one positive cell.** For unbiased random
rounding to the two adjacent endpoints, divide the squared-error expectation by the
square of the input. Endpoints have zero error.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, multiplicative approximation, pp. 27–29; Problem 2.11(1), p. 45. Vadhan discusses
approximation on a multiplicative scale. Unbiased stochastic rounding is the reconstruction rule
studied here. -/
noncomputable def cell (a b x : ℝ) := (x-a)*(b-x)/x^2

/-- **Harmonic worst input and unique minimax grid.** Fix $n>0$ positive cells
with nondecreasing boundaries from $L>0$ to $Lr^n$, $r\ge1$. The worst relative
squared error within each cell is attained at its harmonic midpoint, with a squared
gap identity valid for every positive input. Every grid has a cell attaining at least
$(r-1)^2/(4r)$. All cells meet that common bound exactly when the boundaries form
the geometric grid. Unbiased reconstruction on any grid avoiding the open cell cannot
beat its two-endpoint risk. No assumptions on bit costs or a distribution of inputs.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, multiplicative approximation, pp. 27–29; Problem 2.11(1), p. 45. Vadhan considers
multiplicative approximation. The worst relative inputs and optimal spacing under unbiased
rounding are proved here. -/
theorem design {J : Type*} [Fintype J] (n : ℕ) (pn : 0 < n) (L r : ℝ) (pl : 0 < L) (pr : 1 ≤ r)
    (g : ℕ → ℝ) (start : g 0 = L) (stop : g n = L * r ^ n) (up : ∀ i < n, g i ≤ g (i + 1)) :
    let fee := fun z : ℝ ↦ (z-1)^2/(4*z)
    let hit := fun a b : ℝ ↦ 2*a*b/(a+b)
    (∀ a b x : ℝ,0<a → a≤b → 0<x → fee (b/a)-cell a b x=((a+b)*x-2*a*b)^2/(4*a*b*x^2)) ∧
      (∀ a b : ℝ,0<a → a≤b → hit a b ∈ Set.Icc a b ∧ cell a b (hit a b)=fee (b/a)) ∧
      (∃ i<n,fee r≤fee (g (i+1)/g i)) ∧
      ((∀ i<n,fee (g (i+1)/g i)≤fee r) ↔ ∀ i≤n,g i=L*r^i) ∧
      ∀ (a b x : ℝ) (Y p : J → ℝ),0<a → a<x → x<b → (∀ i,0≤p i) → (∑ i,p i)=1 →
        (∑ i,p i*Y i)=x → (∀ i,Y i≤a ∨ b≤Y i) → cell a b x≤(∑ i,p i*(Y i-x)^2)/x^2 := by
  intro fee hit
  have gap a b x (pa : 0<a) (ab : a≤b) (px : 0<x) :
      fee (b/a)-cell a b x=((a+b)*x-2*a*b)^2/(4*a*b*x^2) := by
    have pb := pa.trans_le ab; dsimp [fee,cell]; field_simp [pa.ne',pb.ne',px.ne']; ring
  have atHit a b (pa : 0<a) (ab : a≤b) : hit a b ∈ Set.Icc a b ∧ cell a b (hit a b)=fee (b/a) := by
    have pb := pa.trans_le ab; have sm := add_pos pa pb
    have hp : 0<hit a b := div_pos (by positivity) sm
    refine ⟨⟨(le_div_iff₀ sm).mpr (by nlinarith [mul_nonneg pa.le (sub_nonneg.mpr ab)]),
      (div_le_iff₀ sm).mpr (by nlinarith [mul_nonneg pb.le (sub_nonneg.mpr ab)])⟩,?_⟩
    have h := gap a b (hit a b) pa ab hp
    have z : (a+b)*hit a b-2*a*b=0 := by dsimp [hit]; field_simp [sm.ne']; ring
    rw [z] at h
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_div,sub_eq_zero] at h
    exact h.symm
  have strict : StrictMonoOn fee (Set.Ici (1:ℝ)) := by
    intro a ha b hb lt
    change 1≤a at ha; change 1≤b at hb
    have ap : 0<a := by linarith
    have bp : 0<b := by linarith
    apply (div_lt_div_iff₀ (by positivity : 0<4*a) (by positivity : 0<4*b)).mpr
    have prod : 0<a*b-1 := by nlinarith [mul_nonneg (sub_nonneg.mpr ha) bp.le]
    nlinarith [mul_pos (sub_pos.mpr lt) prod]
  have gp i (hn : i≤n) : 0<g i := by induction i with
    | zero => simpa [start] using pl
    | succ i ih => exact (ih (by omega)).trans_le (up i (by omega))
  have ratio i (hi : i<n) : 1≤g (i+1)/g i := (one_le_div (gp i hi.le)).mpr (up i hi)
  have lim : (∀ i<n,fee (g (i+1)/g i)≤fee r) ↔ ∀ i≤n,g i=L*r^i := by
    constructor
    · intro bounded
      have step i (hi : i<n) : g (i+1)≤g i*r := by
        have cmp := (strict.le_iff_le (ratio i hi) pr).mp (bounded i hi)
        exact mul_comm r (g i) ▸ (div_le_iff₀ (gp i hi.le)).mp cmp
      have span (i k : ℕ) (h : i+k≤n) : g (i+k)≤g i*r^k := by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ,← mul_assoc]; exact (step (i+k) (by omega)).trans
            (mul_le_mul_of_nonneg_right (ih (by omega)) (by linarith))
      intro i hi; apply le_antisymm
      · simpa [start] using span 0 i (by omega)
      · have v := span i (n-i) (by omega); rw [Nat.add_sub_of_le hi,stop] at v
        have pp : 0<r^(n-i) := pow_pos (by linarith) _
        apply (mul_le_mul_iff_of_pos_right pp).mp
        rw [mul_assoc,← pow_add,Nat.add_sub_of_le hi]; exact v
    · intro h i hi; rw [h i hi.le,h (i+1) hi,pow_succ]
      field_simp [pl.ne',show r≠0 by linarith]; rfl
  refine ⟨gap,atHit,?_,lim,?_⟩
  · by_contra! no; have eq := lim.mp (fun i hi ↦ (no i hi).le)
    have z := no 0 pn; rw [eq 0 (by omega),eq 1 (by omega)] at z; simp [pl.ne'] at z
  · intro a b x Y p pa ax xb nn mass mean side; apply div_le_div_of_nonneg_right _ (sq_nonneg x)
    have non i : 0≤p i*((Y i-a)*(Y i-b)) := by
      rcases side i with l|u
      · exact mul_nonneg (nn i) (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
      · exact mul_nonneg (nn i) (mul_nonneg (by linarith) (by linarith))
    have ident i : p i*(Y i-x)^2=p i*((Y i-a)*(Y i-b))+(a+b-2*x)*(p i*Y i)+(x^2-a*b)*p i := by ring
    simp_rw [ident,sum_add_distrib,← mul_sum,mass,mean]
    nlinarith [sum_nonneg (s := univ) (fun i _ ↦ non i)]

end MathlibExt.Probability.RelativeRoundingGridDesign

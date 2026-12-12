/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Product Poisson balance for open systems of independent particles

The one-site Poisson recursion gives pointwise global balance for immigration, removal, and
first-order transport. Neither the rates nor the intensities need to be divided by a stationary
mean, so unoccupied sites are included.
-/

@[expose] public section

open MeasureTheory Finset Function
open scoped NNReal

namespace ProbabilityTheory

/-- **Predecessor weight for an arrival.** On a vector `x` of natural counts, this is zero
when `x j = 0`, and otherwise the weight `w` with one particle removed from site `j`.

Sources: derived from the incoming terms of the chemical master equation; Jahnke and Huisinga,
*Journal of Mathematical Biology* 54 (2007), 1–26, §2, https://doi.org/10.1007/s00285-006-0034-x. -/
noncomputable def arrivalPredecessor {I : Type*} [DecidableEq I] (w : (I → ℕ) → ℝ)
    (x : I → ℕ) (j : I) : ℝ := if x j = 0 then 0 else w (update x j (x j - 1))

private theorem poisson_succ (c : ℝ≥0) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * (poissonMeasure c).real {n + 1} =
      (c : ℝ) * (poissonMeasure c).real {n} := by
  simp only [poissonMeasure_real_singleton, pow_succ, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  field_simp

/-- **Global balance for immigration, removal, and transport.** For a finite set of sites and a
measure `Q` of finite total mass on natural count vectors, write `w x = Q.real {x}`. At every
state, the sum of the
incoming immigration, transfer, and removal fluxes equals `w x` times the total outgoing rate.
`b` and `d` are the immigration and per-particle removal coefficients; `T i j` is the
per-particle rate from `i` to `j`. Self-transfers `T i i` appear on both sides and cancel.
As an equality the flux formula also applies to signed rates.

Sources: Jahnke and Huisinga, *Journal of Mathematical Biology* 54 (2007), §2,
https://doi.org/10.1007/s00285-006-0034-x. -/
noncomputable def OpenTransportBalance {I : Type*} [Fintype I] [DecidableEq I]
    (b d : I → ℝ) (T : I → I → ℝ) (Q : Measure (I → ℕ)) : Prop :=
  let w := fun y : I → ℕ => Q.real {y}
  IsFiniteMeasure Q ∧ ∀ x, (∑ j, (b j * arrivalPredecessor w x j + arrivalPredecessor (fun y =>
        ∑ i, T i j * (y i + 1 : ℕ) * w (update y i (y i + 1))) x j +
        d j * (x j + 1 : ℕ) * w (update x j (x j + 1)))) =
      ∑ i, (b i + (d i + ∑ j, T i j) * x i) * w x

private theorem poisson_product_succ {I : Type*} [Fintype I] [DecidableEq I] (c : I → ℝ≥0)
    (y : I → ℕ) (i : I) :
    let w := fun z : I → ℕ => (Measure.pi fun j => poissonMeasure (c j)).real {z}
    ((y i + 1 : ℕ) : ℝ) * w (update y i (y i + 1)) = c i * w y := by
  classical
  let w := fun z : I → ℕ => (Measure.pi fun j => poissonMeasure (c j)).real {z}
  have mass (z : I → ℕ) : w z = ∏ j, (poissonMeasure (c j)).real {z j} := by
    simp [w, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  change _ * w _ = _ * w _
  rw [mass, mass, ← mul_prod_erase univ _ (mem_univ i),
    ← mul_prod_erase univ (fun s => (poissonMeasure (c s)).real {y s}) (mem_univ i),
    update_self, ← mul_assoc, poisson_succ, mul_assoc]
  congr 2
  apply prod_congr rfl
  intro j hj
  rw [update_of_ne (ne_of_mem_erase hj)]

/-- **Pointwise stationary product law for an open transport network.** On a finite set of sites,
let `b` be the immigration rates, `d` the per-particle death rates, and `T i j` the per-particle
transfer rates. If each nonnegative intensity `c j` balances its total incoming and outgoing
flux, the product of the Poisson laws of these intensities satisfies global balance at every
count state. The three terms on the left are immigration, transfer, and removal into that state;
the right is its mass times its total exit rate. In a stochastic model the rates are nonnegative;
the algebraic identity also holds for real coefficients. Zero intensities are allowed.

Sources: Filatova, Popović and Grima (2021), constitutive limit following Eq. (9), citing
Jahnke and Huisinga, *Journal of Mathematical Biology* 54 (2007), 1–26,
https://doi.org/10.1007/s00285-006-0034-x; the pointwise verification is derived here. -/
theorem poisson_pi_transport_balance {I : Type*} [Fintype I] [DecidableEq I] (c : I → ℝ≥0)
    (b d : I → ℝ) (T : I → I → ℝ)
    (h : ∀ j, b j + ∑ i, T i j * c i = (d j + ∑ i, T j i) * c j) :
    OpenTransportBalance b d T (Measure.pi fun i => poissonMeasure (c i)) := by
  classical
  refine ⟨inferInstance, ?_⟩
  intro x
  let w (y : I → ℕ) := (Measure.pi (fun i => poissonMeasure (c i))).real {y}
  have up (y : I → ℕ) (i : I) : ((y i + 1 : ℕ) : ℝ) * w (update y i (y i + 1)) = c i * w y :=
    poisson_product_succ c y i
  have down (j : I) : c j * arrivalPredecessor w x j = (x j : ℝ) * w x := by
    cases hn : x j with
    | zero => simp [arrivalPredecessor, hn]
    | succ n =>
      have e := up (update x j n) j
      simp only [update_self, update_idem] at e
      have hu : update x j (n + 1) = x := by rw [← hn, update_eq_self]
      rw [hu] at e
      simpa [arrivalPredecessor, hn] using e.symm
  have moves (j : I) : arrivalPredecessor (fun y =>
      ∑ i, T i j * (y i + 1 : ℕ) * w (update y i (y i + 1))) x j =
      (∑ i, T i j * c i) * arrivalPredecessor w x j := by
    unfold arrivalPredecessor
    split_ifs
    · simp
    · simp_rw [mul_assoc, up]
      rw [sum_mul]
      apply sum_congr rfl
      intro i _
      ring
  have total : ∑ j, d j * (c j : ℝ) = ∑ j, b j := by
    have H := sum_congr (s₁ := univ) rfl (fun j _ => h j)
    simp only [add_mul, sum_add_distrib, sum_mul] at H
    have t : (∑ j, ∑ i, T i j * (c i : ℝ)) = ∑ i, ∑ j, T i j * c i := sum_comm
    linarith only [H, t]
  change ∑ j, (b j * arrivalPredecessor w x j + _ + _) = _
  calc _ = ∑ j, ((d j + ∑ i, T j i) * (x j : ℝ) * w x + d j * c j * w x) := by
          apply sum_congr rfl
          intro j _
          rw [moves, ← add_mul, h, mul_assoc (d j + _) (c j : ℝ), down,
            mul_assoc (d j) _ _, up]
          ring
       _ = _ := by
          simp only [add_mul, sum_add_distrib, ← sum_mul]
          rw [total]
          ring

section Uniqueness

variable {I : Type*} [Fintype I] [DecidableEq I]

private abbrev Counts (I : Type*) := I → ℕ

private def bump (j : I) (x : Counts I) := update x j (x j + 1)

private def lower (j : I) (x : Counts I) := update x j (x j - 1)

private theorem lower_bump (j : I) (x : Counts I) : lower j (bump j x) = x := by
  simp [lower, bump, update_idem, update_eq_self]

private theorem bump_lower (j : I) (x : Counts I) (h : x j ≠ 0) : bump j (lower j x) = x := by
  simp [lower, bump, update_idem, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h), update_eq_self]

private theorem bump_injective (j : I) : Injective (bump j : Counts I → Counts I) :=
  (show LeftInverse (lower j) (bump j) from lower_bump j).injective

private theorem pred_bump (f : Counts I → ℝ) (j : I) (x : Counts I) :
    arrivalPredecessor f (bump j x) j = f x := by
  change (if bump j x j = 0 then 0 else f (lower j (bump j x))) = _
  rw [lower_bump]
  simp [bump]

private theorem hasSum_arrive {f : Counts I → ℝ} {v : ℝ} (j : I) (h : HasSum f v) :
    HasSum (fun x => arrivalPredecessor f x j) v := by
  apply ((bump_injective j).hasSum_iff (f := fun x => arrivalPredecessor f x j) ?_).mp
  · simpa only [comp_def, pred_bump] using h
  · intro x hx
    by_cases hz : x j = 0
    · simp [arrivalPredecessor, hz]
    · exact (hx ⟨lower j x, bump_lower j x hz⟩).elim

private noncomputable def departure (w : Counts I → ℝ) (j : I) (x : Counts I) :=
  ((x j + 1 : ℕ) : ℝ) * w (bump j x)

private theorem hasSum_depart {w : Counts I → ℝ} {v : ℝ} (j : I)
    (h : HasSum (fun x => (x j : ℝ) * w x) v) : HasSum (departure w j) v := by
  have hc := ((bump_injective j).hasSum_iff (f := fun x => (x j : ℝ) * w x) (by
    intro x hx
    by_cases hz : x j = 0
    · simp [hz]
    · exact (hx ⟨lower j x, bump_lower j x hz⟩).elim)).mpr h
  simpa [comp_def, departure, bump] using hc

private noncomputable def influx (b d : I → ℝ) (T : I → I → ℝ) (w : Counts I → ℝ) (x : Counts I) :=
  ∑ j, (b j * arrivalPredecessor w x j +
    arrivalPredecessor (fun y => ∑ i, T i j * departure w i y) x j + d j * departure w j x)

private noncomputable def exitRate (b d : I → ℝ) (T : I → I → ℝ) (x : Counts I) :=
  ∑ i, (b i + (d i + ∑ j, T i j) * x i)

private def Bal (b d : I → ℝ) (T : I → I → ℝ) (w : Counts I → ℝ) : Prop :=
  ∀ x, influx b d T w x = exitRate b d T x * w x

private theorem bal_of_measure {b d : I → ℝ} {T : I → I → ℝ} {Q : Measure (Counts I)}
    (h : OpenTransportBalance b d T Q) : Bal b d T (fun x => Q.real {x}) := by
  intro x
  simpa only [influx, exitRate, departure, bump, sum_mul, mul_assoc] using h.2 x

private theorem influx_mono {b d : I → ℝ} {T : I → I → ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d)
    (ht : ∀ i j, 0 ≤ T i j) {w v : Counts I → ℝ} (hw : w ≤ v) (x : Counts I) :
    influx b d T w x ≤ influx b d T v x := by
  apply sum_le_sum
  intro j _
  unfold arrivalPredecessor departure
  split_ifs <;> gcongr <;> first | exact hw _ | exact hb _ | exact hd _ | exact ht _ _ | positivity

private theorem influx_zero (b d : I → ℝ) (T : I → I → ℝ) (x : Counts I) :
    influx b d T (fun _ => 0) x = 0 := by
  simp [influx, arrivalPredecessor, departure]

private theorem bal_scale {b d : I → ℝ} {T : I → I → ℝ} {w : Counts I → ℝ} (h : Bal b d T w)
    (a : ℝ) : Bal b d T (fun x => a * w x) := by
  intro x
  calc _ = a * influx b d T w x := by
          unfold influx
          rw [mul_sum]
          apply sum_congr rfl
          intro j _
          unfold arrivalPredecessor departure
          split_ifs
          · ring
          · simp only [mul_add, mul_sum]
            have e (y : Counts I) : (∑ i, T i j * (((y i + 1 : ℕ) : ℝ) * (a * w (bump i y)))) =
                ∑ i, a * (T i j * (((y i + 1 : ℕ) : ℝ) * w (bump i y))) := by
              apply sum_congr rfl
              intro i _
              ring
            rw [e]
            ring
       _ = _ := by rw [h x]; ring

private theorem bal_sub {b d : I → ℝ} {T : I → I → ℝ} {w v : Counts I → ℝ}
    (hw : Bal b d T w) (hv : Bal b d T v) : Bal b d T (fun x => w x - v x) := by
  intro x
  calc _ = influx b d T w x - influx b d T v x := by
          unfold influx
          rw [← sum_sub_distrib]
          apply sum_congr rfl
          intro j _
          unfold arrivalPredecessor departure
          split_ifs <;> simp only [mul_sub, sum_sub_distrib] <;> ring
       _ = _ := by rw [hw x, hv x]; ring

private theorem flux_sums {b d : I → ℝ} {T : I → I → ℝ} {w : Counts I → ℝ}
    (hw : Summable w) (hx : ∀ i, Summable (fun x => (x i : ℝ) * w x)) :
    ∃ t, HasSum (influx b d T w) t ∧ HasSum (fun x => exitRate b d T x * w x) t := by
  let M := ∑' x, w x
  let N (i : I) := ∑' x, (x i : ℝ) * w x
  have hM : HasSum w M := hw.hasSum
  have hN (i : I) : HasSum (fun x => (x i : ℝ) * w x) (N i) := (hx i).hasSum
  have out (i : I) := hasSum_depart i (hN i)
  let t := ∑ j, (b j * M + (∑ i, T i j * N i) + d j * N j)
  refine ⟨t, ?_, ?_⟩
  · apply hasSum_sum
    intro j _
    exact (((hasSum_arrive j hM).mul_left (b j)).add (hasSum_arrive j
      (hasSum_sum (fun i _ => (out i).mul_left (T i j))))).add ((out j).mul_left (d j))
  · have hout : HasSum (fun x => ∑ i, (b i * w x + (d i + ∑ j, T i j) * ((x i : ℝ) * w x)))
        (∑ i, (b i * M + (d i + ∑ j, T i j) * N i)) :=
      hasSum_sum (fun i _ => (hM.mul_left (b i)).add ((hN i).mul_left _))
    have he : (∑ i, (b i * M + (d i + ∑ j, T i j) * N i)) = t := by
      dsimp [t]
      simp only [add_mul, sum_add_distrib, sum_mul]
      rw [sum_comm (f := fun j i => T i j * N i)]
      ring
    rw [← he]
    simpa only [exitRate, sum_mul, add_mul, mul_assoc] using hout

private theorem min_balance {b d : I → ℝ} {T : I → I → ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d)
    (ht : ∀ i j, 0 ≤ T i j) {u v : Counts I → ℝ} (hu : Bal b d T u) (hv : Bal b d T v)
    (hup : 0 ≤ u) (hvp : 0 ≤ v) (hs : Summable v)
    (hm : ∀ i, Summable (fun x => (x i : ℝ) * v x)) : Bal b d T (fun x => min (u x) (v x)) := by
  let w (x : Counts I) := min (u x) (v x)
  have hw : 0 ≤ w := fun x => le_min (hup x) (hvp x)
  have hle : w ≤ v := fun _ => min_le_right ..
  have hs' := hs.of_nonneg_of_le hw hle
  have hm' (i : I) : Summable (fun x => (x i : ℝ) * w x) := (hm i).of_nonneg_of_le
    (fun x => mul_nonneg (Nat.cast_nonneg _) (hw x)) (fun x => by gcongr; exact hle x)
  obtain ⟨t, hin, hout⟩ := flux_sums (b := b) (d := d) (T := T) hs' hm'
  have hpoint (x : Counts I) : influx b d T w x ≤ exitRate b d T x * w x := by
    by_cases h : u x ≤ v x
    · rw [show w x = u x from min_eq_left h, ← hu x]
      exact influx_mono hb hd ht (fun _ => min_le_left ..) x
    · rw [show w x = v x from min_eq_right (le_of_not_ge h), ← hv x]
      exact influx_mono hb hd ht hle x
  intro x
  apply le_antisymm (hpoint x)
  by_contra! h
  have hlt := Summable.tsum_lt_tsum hpoint h hin.summable hout.summable
  exact (lt_irrefl t) (hin.tsum_eq ▸ hout.tsum_eq ▸ hlt)

end Uniqueness

end ProbabilityTheory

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
mean, so unoccupied sites are included. If every site can reach removal at a positive rate,
the product law is the unique stationary probability. For uniqueness, take the minimum of two
stationary weights scaled to agree at the empty state. The minimum is stationary by conservation
of its total flux, which is finite because it is bounded by the scaled Poisson weight. Both
nonnegative differences vanish at the empty state, hence along every path draining there.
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
measure `Q` on natural count vectors, require that `Q` has finite total mass. Writing
`w x = Q.real {x}`, require at each state that the sum of incoming immigration, transfer, and
removal fluxes equals `w x` times the total outgoing rate.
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
the right is its mass times the total exit rate (including the same cancelling self-transfers
`T i i` as on the left). In a stochastic model the rates are nonnegative; the algebraic
identity also holds for real coefficients. Zero intensities are allowed.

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

variable {I : Type*} [DecidableEq I]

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
  change HasSum (fun x => ((x j + 1 : ℕ) : ℝ) * w (bump j x)) v
  simpa only [comp_def, bump, update_self] using hc

variable [Fintype I]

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
  have hp {f g : Counts I → ℝ} (hfg : f ≤ g) (j : I) :
      arrivalPredecessor f x j ≤ arrivalPredecessor g x j := by
    unfold arrivalPredecessor
    split_ifs
    · rfl
    · exact hfg _
  have hdep (i : I) (y : Counts I) : departure w i y ≤ departure v i y :=
    mul_le_mul_of_nonneg_left (hw _) (Nat.cast_nonneg _)
  apply sum_le_sum
  intro j _
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hp hw j) (hb j))
    (hp (fun y => sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hdep i y) (ht i j)) j))
    (mul_le_mul_of_nonneg_left (hdep j x) (hd j))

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
  rw [hin.tsum_eq, hout.tsum_eq] at hlt
  exact (lt_irrefl t) hlt

omit [Fintype I] in
private theorem of_zero_and_bumps [Finite I] {D : Counts I → Prop} (hz : D 0)
    (hnext : ∀ x, D x → ∀ j, D (bump j x)) (x : Counts I) : D x := by
  let := Fintype.ofFinite I
  suffices aux : ∀ n y, (∑ i, y i) = n → D y from aux _ x rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro y hy
    by_cases he : y = 0
    · rwa [he]
    · obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
        by_contra! hn
        exact he (funext hn)
      let z := lower i y
      have hu : bump i z = y := bump_lower i y hi
      have count (w : Counts I) : ∑ j, bump i w j = (∑ j, w j) + 1 := by
        have h := sum_update_of_mem (mem_univ i) w (w i)
        rw [update_eq_self] at h
        rw [h, bump, sum_update_of_mem (mem_univ i)]
        omega
      have hh := count z
      rw [hu, hy] at hh
      exact hu ▸ hnext z (ih (∑ i, z i) (by omega) z rfl) i

private theorem zero_of_drainage {b d : I → ℝ} {T : I → I → ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d)
    (ht : ∀ i j, 0 ≤ T i j) (path : ∀ i, ∃ j, Relation.ReflTransGen (fun u v => 0 < T u v) i j ∧
      0 < d j) {w : Counts I → ℝ} (hw : 0 ≤ w) (h : Bal b d T w) (h0 : w 0 = 0) :
    ∀ x, w x = 0 := by
  have hdep (x : Counts I) (j : I) : 0 ≤ departure w j x := mul_nonneg (Nat.cast_nonneg _) (hw _)
  have hpred (x : Counts I) (j : I) (f : Counts I → ℝ) (hf : 0 ≤ f) :
      0 ≤ arrivalPredecessor f x j := by
    unfold arrivalPredecessor
    split_ifs
    · rfl
    · exact hf _
  let transfers (j : I) (y : Counts I) := ∑ i, T i j * departure w i y
  have htr (j : I) (y : Counts I) : 0 ≤ transfers j y :=
    sum_nonneg (fun i _ => mul_nonneg (ht i j) (hdep y i))
  let flux (x : Counts I) (j : I) := b j * arrivalPredecessor w x j +
    arrivalPredecessor (transfers j) x j + d j * departure w j x
  have h1 (x : Counts I) (j : I) := mul_nonneg (hb j) (hpred x j w hw)
  have h2 (x : Counts I) (j : I) := hpred x j (transfers j) (htr j)
  have h3 (x : Counts I) (j : I) := mul_nonneg (hd j) (hdep x j)
  have hf (x : Counts I) (j : I) : 0 ≤ flux x j := add_nonneg (add_nonneg (h1 x j) (h2 x j))
    (h3 x j)
  have both (x : Counts I) (hz : w x = 0) (j : I) :
      arrivalPredecessor (transfers j) x j = 0 ∧ d j * departure w j x = 0 := by
    have H : (∑ j, flux x j) = 0 := (h x).trans (by rw [hz, mul_zero])
    have hh := single_le_sum (s := univ) (fun i _ => hf x i) (mem_univ j)
    rw [H] at hh
    dsimp only [flux] at hh
    constructor <;> linarith only [hh, h1 x j, h2 x j, h3 x j]
  intro x
  apply of_zero_and_bumps (D := fun z => w z = 0) h0 _ x
  intro y hy i
  obtain ⟨j, hij, hdj⟩ := path i
  have empty (a : I) (he : departure w a y = 0) : w (bump a y) = 0 :=
    (mul_eq_zero.mp he).resolve_left (by positivity)
  induction hij using Relation.ReflTransGen.head_induction_on with
  | refl => exact empty j ((mul_eq_zero.mp (both y hy j).2).resolve_left hdj.ne')
  | @head a m edge _ ih =>
    have hz := (both (bump m y) ih m).1
    rw [pred_bump] at hz
    have hh := single_le_sum (s := univ) (fun t _ => mul_nonneg (ht t m) (hdep y t)) (mem_univ a)
    change T a m * departure w a y ≤ transfers m y at hh
    rw [hz] at hh
    exact empty a ((mul_eq_zero.mp (le_antisymm hh (mul_nonneg edge.le (hdep y a)))).resolve_left
      edge.ne')

private theorem singleton_total {A : Type*} [Countable A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (Q : Measure A) [IsProbabilityMeasure Q] :
    HasSum (fun x => Q.real {x}) 1 := by
  have hU : (⋃ x : A, ({x} : Set A)) = Set.univ := by ext y; simp
  have h : (∑' x : A, Q {x}) = 1 := calc
    _ = Q (⋃ x : A, {x}) := (measure_iUnion (fun i j hij => Set.disjoint_singleton.mpr hij)
      (fun x : A => measurableSet_singleton x)).symm
    _ = 1 := by rw [hU, measure_univ]
  have ht : (∑' x : A, Q {x}) ≠ ⊤ := by rw [h]; exact ENNReal.one_ne_top
  have hh := ENNReal.hasSum_toReal ht
  rw [← ENNReal.tsum_toReal_eq (fun x : A => measure_ne_top Q {x}), h, ENNReal.toReal_one] at hh
  exact hh

private theorem measure_ext_singletons {A : Type*} [Countable A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {Q P : Measure A} [IsFiniteMeasure Q] [IsFiniteMeasure P]
    (h : ∀ x : A, Q.real {x} = P.real {x}) : Q = P := by
  ext s _
  have hs : (⋃ x : s, ({x.val} : Set A)) = s := by ext x; simp
  have disj : Pairwise (fun a b : s => Disjoint ({a.val} : Set A) {b.val}) :=
    fun _ _ hab => Set.disjoint_singleton.mpr (fun e => hab (Subtype.ext e))
  calc Q s = ∑' x : s, Q {x.val} := by
         rw [← measure_iUnion disj (fun x => measurableSet_singleton x.val), hs]
       _ = ∑' x : s, P {x.val} := tsum_congr fun x =>
         (measureReal_eq_measureReal_iff (measure_ne_top Q _) (measure_ne_top P _)).mp (h x.val)
       _ = P s := by rw [← measure_iUnion disj (fun x => measurableSet_singleton x.val), hs]

/-- **Uniqueness of the stationary Poisson product in a draining transport network.** On a
finite set of sites, assume all immigration, death and transfer rates are nonnegative and that
every site has a (possibly empty) directed path of strictly positive transfer rates to a site
with strictly positive death rate. If the product of Poisson laws with nonnegative intensities
`c` satisfies the stationary master equation, every probability measure satisfying that same
equation equals this product. Neither strict positivity of the intensities nor finite first
moments of the competing probability measure are assumed.

Sources: derived here by comparing the coordinatewise minimum of two scaled stationary weights;
the product law is the constitutive law discussed by Filatova, Popović and Grima (2021), §2.2,
following Eq. (9), https://doi.org/10.1007/s11538-020-00827-7. -/
theorem eq_poisson_pi_of_transport_balance (c : I → ℝ≥0) (b d : I → ℝ) (T : I → I → ℝ)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (ht : ∀ i j, 0 ≤ T i j)
    (path : ∀ i, ∃ j, Relation.ReflTransGen (fun u v => 0 < T u v) i j ∧ 0 < d j)
    (hP : OpenTransportBalance b d T (Measure.pi fun i => poissonMeasure (c i)))
    (Q : Measure (I → ℕ)) [IsProbabilityMeasure Q] (hQ : OpenTransportBalance b d T Q) :
    Q = Measure.pi fun i => poissonMeasure (c i) := by
  classical
  let P := Measure.pi fun i => poissonMeasure (c i)
  let p (x : Counts I) := P.real {x}
  let q (x : Counts I) := Q.real {x}
  have hp : 0 ≤ p := fun _ => measureReal_nonneg
  have hq : 0 ≤ q := fun _ => measureReal_nonneg
  have sp : HasSum p 1 := singleton_total P
  have sq : HasSum q 1 := singleton_total Q
  have hpos : 0 < p 0 := by
    have mass : p 0 = ∏ i, (poissonMeasure (c i)).real {0} := by
      simp [p, P, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
    rw [mass]
    exact prod_pos fun i _ => by
      simpa [poissonMeasure_real_singleton] using Real.exp_pos (-(c i : ℝ))
  have hm (j : I) : Summable (fun x => (x j : ℝ) * p x) := by
    have h := (hasSum_arrive j sp).summable.mul_left (c j : ℝ)
    apply h.congr
    intro x
    by_cases hz : x j = 0
    · simp [arrivalPredecessor, hz]
    · have e := poisson_product_succ c (lower j x) j
      change (((lower j x j + 1 : ℕ) : ℝ) * p (bump j (lower j x))) = c j * p (lower j x) at e
      rw [bump_lower j x hz] at e
      simpa [arrivalPredecessor, hz, lower, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hz)]
        using e.symm
  let u (x : Counts I) := p 0 * q x
  let v (x : Counts I) := q 0 * p x
  let m (x : Counts I) := min (u x) (v x)
  have hu : Bal b d T u := bal_scale (bal_of_measure hQ) _
  have hv : Bal b d T v := bal_scale (bal_of_measure hP) _
  have hu' : 0 ≤ u := fun x => mul_nonneg hpos.le (hq x)
  have hv' : 0 ≤ v := fun x => mul_nonneg (hq 0) (hp x)
  have hm' : Bal b d T m := min_balance hb hd ht hu hv hu' hv' (sp.summable.mul_left _) (fun i => by
    simpa only [v, mul_left_comm (q 0)] using (hm i).mul_left (q 0))
  have he : u 0 = v 0 := mul_comm ..
  have hu0 := zero_of_drainage hb hd ht path (w := fun x => u x - m x)
    (fun x => sub_nonneg.mpr (min_le_left ..)) (bal_sub hu hm') (by simp [m, he])
  have hv0 := zero_of_drainage hb hd ht path (w := fun x => v x - m x)
    (fun x => sub_nonneg.mpr (min_le_right ..)) (bal_sub hv hm') (by simp [m, he])
  have same (x : Counts I) : u x = v x :=
    (sub_eq_zero.mp (hu0 x)).trans (sub_eq_zero.mp (hv0 x)).symm
  have sumU : HasSum u (p 0) := by simpa only [mul_one] using sq.mul_left (p 0)
  have sumV : HasSum v (q 0) := by simpa only [mul_one] using sp.mul_left (q 0)
  have roots : p 0 = q 0 := (sumU.congr_fun (fun x => (same x).symm)).unique sumV
  apply measure_ext_singletons
  intro x
  have h := same x
  change p 0 * q x = q 0 * p x at h
  rw [← roots] at h
  exact mul_left_cancel₀ hpos.ne' h

end Uniqueness

end ProbabilityTheory

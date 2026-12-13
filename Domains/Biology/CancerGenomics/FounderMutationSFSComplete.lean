/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.FounderMutationSFS
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.MeasurableSpace.NCard
import Mathlib.Probability.CDF
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Founder mutations in the two-type tumour model: limit theorems

Complete proofs of the two limit theorems of Tung and Durrett (2021) for the two-type tumour model
of `Domains.Biology.CancerGenomics.FounderMutationSFS`:

* `tendsto_typeOneSize` (Theorem 1): the scaled type-1 population
  $e^{-\lambda_1 (t - s_{1/2})} Z_1^*(t)$ converges in distribution to the $\alpha$-stable
  Poisson sum $\bar{V}_1 = \sum_j \xi_j$ encoded by `founderSum (c_α V₀) α`.
* `lintegral_founderCount` (Eq. (4)): the expected number of founder mutations at frequency at
  least $f \in (0, 1)$ is $\mathrm{SFS}_{1A}(f) = \frac{\sin(\pi \alpha)}{\pi \alpha}
  (1 / f - 1)^\alpha$.

## References

* H.-R. Tung, R. Durrett, *Signatures of neutral evolution in exponentially growing tumors: A
  theoretical perspective*, PLoS Comput. Biol. 17 (2021) e1008701,
  <https://doi.org/10.1371/journal.pcbi.1008701>, PMCID PMC7904140: Limit theorems (Eq. (3),
  Theorem 1), Site frequency spectrum (Eq. (4)).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology ENNReal NNReal BoundedContinuousFunction unitInterval

namespace WantedExt.Biology.CancerGenomics.FounderMutationSFSWanted

open Domains.Biology.CancerGenomics.FounderMutationSFS
open Domains.Biology.CancerGenomics.BirthDeathTumourTree

/-! ### Section 1: Exact Laplace transform of `popSize 1 1 (1 - l₁) τ` -/

private def sumSplit (α β : Type) : Bool → Type
  | false => β
  | true => α

private lemma infinitePi_sum_prod {α β X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] :
    (Measure.infinitePi (fun _ : α ⊕ β => μ)).map
        (fun f => (fun a => f (Sum.inl a), fun b => f (Sum.inr b))) =
      (Measure.infinitePi (fun _ : α => μ)).prod (Measure.infinitePi (fun _ : β => μ)) := by
  let e1 : (Σ b : Bool, sumSplit α β b) ≃ α ⊕ β :=
    { toFun := fun s => match s with | ⟨false, y⟩ => Sum.inr y | ⟨true, x⟩ => Sum.inl x
      invFun := fun s => match s with | Sum.inl x => ⟨true, x⟩ | Sum.inr y => ⟨false, y⟩
      left_inv := fun ⟨b, k⟩ => by cases b <;> rfl
      right_inv := fun s => by cases s <;> rfl }
  have h1 : (Measure.infinitePi (fun _ : α ⊕ β => μ)).map
      (fun f (p : Σ b : Bool, sumSplit α β b) => f (e1 p)) =
      Measure.infinitePi (fun _ : Σ b : Bool, sumSplit α β b => μ) :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : α ⊕ β => μ) e1.injective
  have h2 := Measure.infinitePi_map_piCurry (μ := fun (b : Bool) (_ : sumSplit α β b) => μ)
  have h3 : (Measure.infinitePi fun b : Bool =>
      Measure.infinitePi (fun _ : sumSplit α β b => μ)).map
      (fun g => (g true, g false)) =
      (Measure.infinitePi (fun _ : α => μ)).prod (Measure.infinitePi (fun _ : β => μ)) :=
    Measure.infinitePi_map_eval_prod
      (P := fun b : Bool => Measure.infinitePi (fun _ : sumSplit α β b => μ))
      (i := true) (j := false) (by decide)
  have hcomp : (fun f : α ⊕ β → X => (fun a => f (Sum.inl a), fun b => f (Sum.inr b))) =
      (fun g : ∀ b : Bool, sumSplit α β b → X => (g true, g false)) ∘
      ((MeasurableEquiv.piCurry (fun (b : Bool) (_ : sumSplit α β b) => X)) ∘
      (fun f s => f (e1 s))) := by
    funext f; rfl
  have hm1 : Measurable (fun f : α ⊕ β → X => fun s => f (e1 s)) :=
    Measurable.of_eval fun s => measurable_pi_apply (e1 s)
  have hm2 : Measurable (MeasurableEquiv.piCurry (fun (b : Bool) (_ : sumSplit α β b) => X)) :=
    (MeasurableEquiv.piCurry (fun (b : Bool) (_ : sumSplit α β b) => X)).measurable
  have hm3 : Measurable (fun g : ∀ b : Bool, sumSplit α β b → X =>
      ((g true : α → X), (g false : β → X))) :=
    (measurable_pi_apply true).prodMk (measurable_pi_apply false)
  have h12 : (Measure.infinitePi (fun _ : α ⊕ β => μ)).map
      ((MeasurableEquiv.piCurry (fun (b : Bool) (_ : sumSplit α β b) => X)) ∘
        (fun f s => f (e1 s))) =
      Measure.infinitePi fun b : Bool => Measure.infinitePi (fun _ : sumSplit α β b => μ) := by
    rw [← Measure.map_map hm2 hm1, h1, h2]
  have h123 : (Measure.infinitePi (fun _ : α ⊕ β => μ)).map
      ((fun g : ∀ b : Bool, sumSplit α β b → X => ((g true : α → X), (g false : β → X))) ∘
        ((MeasurableEquiv.piCurry (fun (b : Bool) (_ : sumSplit α β b) => X)) ∘
          (fun f s => f (e1 s)))) =
      (Measure.infinitePi (fun _ : α => μ)).prod (Measure.infinitePi (fun _ : β => μ)) := by
    rw [← Measure.map_map hm3 (hm2.comp hm1), h12, h3]
  exact (congrArg (fun F => (Measure.infinitePi (fun _ : α ⊕ β => μ)).map F) hcomp).trans h123

private def rootShift (x : Bool) (ω : Noise) : Noise :=
  fun c => ω (c.1, c.2 ++ [x])

private lemma measurable_rootShift (x : Bool) : Measurable (rootShift x) :=
  Measurable.of_eval fun c : Cell => measurable_pi_apply (c.1, c.2 ++ [x])

private lemma map_noiseLaw_root_split (m : ℝ≥0) :
    (noiseLaw m).map (fun ω => (ω (0, []), (rootShift false ω, rootShift true ω))) =
      (cellLaw m).prod ((noiseLaw m).prod (noiseLaw m)) := by
  let ι : Unit ⊕ (Cell ⊕ Cell) → Cell := fun s => match s with
    | Sum.inl () => (0, [])
    | Sum.inr (Sum.inl c) => (c.1, c.2 ++ [false])
    | Sum.inr (Sum.inr c) => (c.1, c.2 ++ [true])
  have hι : Function.Injective ι := by
    intro a b hab
    rcases a with ⟨⟩ | c1 | c1 <;> rcases b with ⟨⟩ | c2 | c2 <;>
      simp only [ι, Prod.mk.injEq] at hab
    · rfl
    · exact absurd hab.2.symm (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
    · exact absurd hab.2.symm (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
    · exact absurd hab.2 (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
    · exact congrArg (Sum.inr ∘ Sum.inl)
        (Prod.ext hab.1 (List.append_cancel_right hab.2))
    · have h := congrArg List.getLast? hab.2
      simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_singleton, Option.some.injEq, Bool.false_eq_true] at h
    · exact absurd hab.2 (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
    · have h := congrArg List.getLast? hab.2
      simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_singleton, Option.some.injEq, Bool.true_eq_false] at h
    · exact congrArg (Sum.inr ∘ Sum.inr)
        (Prod.ext hab.1 (List.append_cancel_right hab.2))
  have h1 : (noiseLaw m).map (fun ω s => ω (ι s)) =
      Measure.infinitePi (fun _ : Unit ⊕ (Cell ⊕ Cell) => cellLaw m) := by
    unfold noiseLaw
    exact Measure.map_infinitePi_infinitePi_of_inj hι
  have h2 := infinitePi_sum_prod (α := Unit) (β := Cell ⊕ Cell) (cellLaw m)
  have h3 := infinitePi_sum_prod (α := Cell) (β := Cell) (cellLaw m)
  have hunit : (Measure.infinitePi (fun _ : Unit => cellLaw m)).map (fun f => f ()) = cellLaw m :=
    Measure.infinitePi_map_eval _ ()
  have hcomp : (fun ω : Noise => (ω (0, []), (rootShift false ω, rootShift true ω))) =
      (Prod.map (fun f : Unit → CellNoise => f ())
        (fun g : Cell ⊕ Cell → CellNoise => (fun c => g (.inl c), fun c => g (.inr c)))) ∘
      (fun h : Unit ⊕ (Cell ⊕ Cell) → CellNoise => (fun u => h (.inl u), fun v => h (.inr v))) ∘
      (fun ω s => ω (ι s)) := by
    funext ω; rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop), h1, h2,
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), hunit, h3]
  rfl

private lemma isBorn_append (b d : ℝ) (ω : Noise) (x : Bool) (p : List Bool) :
    IsBorn 1 b d ω 0 (p ++ [x]) ↔
      Divides b d ω (0, []) ∧ IsBorn 1 b d (rootShift x ω) 0 p := by
  induction p with
  | nil => simp [IsBorn, Divides]
  | cons y p ih => simp only [List.cons_append, IsBorn, ih, Divides, rootShift]; tauto

private lemma birthTime_append (b d : ℝ) (ω : Noise) (x : Bool) (p : List Bool) :
    birthTime b d ω 0 (p ++ [x]) =
      lifetime b d ω (0, []) + birthTime b d (rootShift x ω) 0 p := by
  induction p with
  | nil => simp [birthTime]
  | cons y p ih =>
    have hlt : lifetime b d ω (0, p ++ [x]) = lifetime b d (rootShift x ω) (0, p) := rfl
    simp only [List.cons_append, birthTime, ih, hlt, add_assoc]

private lemma isAlive_append (b d t : ℝ) (ω : Noise) (x : Bool) (p : List Bool) :
    IsAlive 1 b d ω t (0, p ++ [x]) ↔
      Divides b d ω (0, []) ∧
        IsAlive 1 b d (rootShift x ω) (t - lifetime b d ω (0, [])) (0, p) := by
  have hlt_eq : lifetime b d ω (0, p ++ [x]) = lifetime b d (rootShift x ω) (0, p) := rfl
  simp only [IsAlive, BornBy, isBorn_append, birthTime_append, hlt_eq]
  constructor
  · rintro ⟨⟨⟨hdiv, hborn⟩, hle⟩, hlt⟩
    exact ⟨hdiv, ⟨hborn, by linarith⟩, by linarith⟩
  · rintro ⟨hdiv, ⟨hborn, hle⟩, hlt⟩
    exact ⟨⟨⟨hdiv, hborn⟩, by linarith⟩, by linarith⟩

private lemma isBorn_one_iff (b d : ℝ) (ω : Noise) (i : ℕ) (p : List Bool) :
    IsBorn 1 b d ω i p → i = 0 := by
  induction p with
  | nil => simp [IsBorn]
  | cons _ p ih => intro h; exact ih h.1

private lemma encard_isAlive_root_split {b d t : ℝ} (hbd : 0 < b + d) (ht : 0 ≤ t) (ω : Noise) :
    letI := Classical.propDecidable
    {c | IsAlive 1 b d ω t c}.encard =
      if t < lifetime b d ω (0, []) then 1
      else if Divides b d ω (0, []) then
        {c | IsAlive 1 b d (rootShift false ω) (t - lifetime b d ω (0, [])) c}.encard +
        {c | IsAlive 1 b d (rootShift true ω) (t - lifetime b d ω (0, [])) c}.encard
      else 0 := by
  classical
  split_ifs with hlt hdiv
  · have hset : {c | IsAlive 1 b d ω t c} = {(0, [])} := by
      ext ⟨i, p⟩
      simp only [mem_ofPred_eq, mem_singleton_iff, Prod.mk.injEq]
      constructor
      · intro ha
        have hi : i = 0 := isBorn_one_iff b d ω i p ha.1.1
        subst hi
        cases p using List.reverseRecOn with
        | nil => exact ⟨rfl, rfl⟩
        | append_singleton q x =>
          have hbt : lifetime b d ω (0, []) ≤ birthTime b d ω 0 (q ++ [x]) := by
            rw [birthTime_append]
            linarith [birthTime_nonneg hbd (rootShift x ω) 0 q]
          linarith [ha.1.2]
      · rintro ⟨rfl, rfl⟩
        exact ⟨⟨by simp [IsBorn], by simp [birthTime, ht]⟩, by simp [birthTime, hlt]⟩
    rw [hset, Set.encard_singleton]
  · let S₀ : Set Cell := {c | IsAlive 1 b d (rootShift false ω) (t - lifetime b d ω (0, [])) c}
    let S₁ : Set Cell := {c | IsAlive 1 b d (rootShift true ω) (t - lifetime b d ω (0, [])) c}
    let f₀ : Cell → Cell := fun c => (c.1, c.2 ++ [false])
    let f₁ : Cell → Cell := fun c => (c.1, c.2 ++ [true])
    have hf₀ : Function.Injective f₀ := by
      intro ⟨i1, p1⟩ ⟨i2, p2⟩ h
      simp only [f₀, Prod.mk.injEq, List.append_cancel_right_eq] at h
      exact Prod.ext h.1 h.2
    have hf₁ : Function.Injective f₁ := by
      intro ⟨i1, p1⟩ ⟨i2, p2⟩ h
      simp only [f₁, Prod.mk.injEq, List.append_cancel_right_eq] at h
      exact Prod.ext h.1 h.2
    have hdisj : Disjoint (f₀ '' S₀) (f₁ '' S₁) := by
      rw [Set.disjoint_left]
      rintro _ ⟨⟨i1, p1⟩, _, rfl⟩ ⟨⟨i2, p2⟩, _, h⟩
      simp [f₀, f₁] at h
    have hset : {c | IsAlive 1 b d ω t c} = f₀ '' S₀ ∪ f₁ '' S₁ := by
      ext ⟨i, p⟩
      simp only [mem_ofPred_eq, mem_union, mem_image, Prod.exists, f₀, f₁, Prod.mk.injEq]
      constructor
      · intro ha
        have hi : i = 0 := isBorn_one_iff b d ω i p ha.1.1
        subst hi
        cases p using List.reverseRecOn with
        | nil => exfalso; simp [IsAlive, birthTime] at ha; linarith
        | append_singleton q x =>
          have hq := (isAlive_append b d t ω x q).mp ha |>.2
          cases x
          · exact Or.inl ⟨0, q, hq, rfl, rfl⟩
          · exact Or.inr ⟨0, q, hq, rfl, rfl⟩
      · rintro (⟨j, q, hq, rfl, rfl⟩ | ⟨j, q, hq, rfl, rfl⟩)
        · have hj : j = 0 := isBorn_one_iff b d (rootShift false ω) j q hq.1.1
          subst hj; exact (isAlive_append b d t ω false q).mpr ⟨hdiv, hq⟩
        · have hj : j = 0 := isBorn_one_iff b d (rootShift true ω) j q hq.1.1
          subst hj; exact (isAlive_append b d t ω true q).mpr ⟨hdiv, hq⟩
    rw [hset, Set.encard_union_eq hdisj, hf₀.encard_image, hf₁.encard_image]
  · have hset : {c | IsAlive 1 b d ω t c} = ∅ := by
      ext ⟨i, p⟩
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro ha
      have hi : i = 0 := isBorn_one_iff b d ω i p ha.1.1
      subst hi
      cases p using List.reverseRecOn with
      | nil => simp [IsAlive, birthTime] at ha; linarith
      | append_singleton q x => exact hdiv ((isAlive_append b d t ω x q).mp ha).1
    rw [hset, Set.encard_empty]

private def enatPow (z : ℝ) : ℕ∞ → ℝ
  | (n : ℕ) => z ^ n
  | ⊤ => 0

private lemma enatPow_top (z : ℝ) : enatPow z ⊤ = 0 := rfl
private lemma enatPow_coe (z : ℝ) (n : ℕ) : enatPow z (n : ℕ) = z ^ n := rfl

private lemma enatPow_add (z : ℝ) (a b : ℕ∞) :
    enatPow z (a + b) = enatPow z a * enatPow z b := by
  cases a with
  | top => simp [enatPow_top]
  | coe m =>
    cases b with
    | top => simp [enatPow_top]
    | coe n => rw [← Nat.cast_add, enatPow_coe, enatPow_coe, enatPow_coe, pow_add]

private lemma enatPow_nonneg {z : ℝ} (hz : 0 ≤ z) (a : ℕ∞) : 0 ≤ enatPow z a := by
  cases a with
  | top => simp [enatPow_top]
  | coe n => exact pow_nonneg hz n

private lemma enatPow_le_one {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (a : ℕ∞) :
    enatPow z a ≤ 1 := by
  cases a with
  | top => simp [enatPow_top]
  | coe n => exact pow_le_one₀ hz0 hz1

private lemma measurable_lifetime_loc (b d : ℝ) (c : Cell) :
    Measurable fun ω : Noise => lifetime b d ω c := by
  unfold lifetime
  exact (Real.measurable_log.comp (measurable_subtype_coe.comp
    (measurable_fst.comp (measurable_pi_apply c)))).neg.div_const (b + d)

private lemma measurable_birthTime_loc (b d : ℝ) (i : ℕ) :
    ∀ p : List Bool, Measurable fun ω : Noise => birthTime b d ω i p
  | [] => measurable_const
  | _ :: p => (measurable_birthTime_loc b d i p).add (measurable_lifetime_loc b d (i, p))

private lemma measurableSet_isBorn_loc (N₀ : ℕ) (b d : ℝ) (i : ℕ) :
    ∀ p : List Bool, MeasurableSet {ω : Noise | IsBorn N₀ b d ω i p}
  | [] => MeasurableSet.const _
  | _ :: p => (measurableSet_isBorn_loc N₀ b d i p).inter
      (measurableSet_lt (measurable_subtype_coe.comp (measurable_fst.comp
        (measurable_snd.comp (measurable_pi_apply (i, p))))) measurable_const)

private lemma measurableSet_isAlive_uncurry (N₀ : ℕ) (b d : ℝ) (c : Cell) :
    MeasurableSet {p : ℝ × Noise | IsAlive N₀ b d p.2 p.1 c} := by
  have h1 : MeasurableSet {p : ℝ × Noise | IsBorn N₀ b d p.2 c.1 c.2} :=
    (measurableSet_isBorn_loc N₀ b d c.1 c.2).preimage measurable_snd
  have hbt : Measurable fun p : ℝ × Noise => birthTime b d p.2 c.1 c.2 :=
    (measurable_birthTime_loc b d c.1 c.2).comp measurable_snd
  have hlt : Measurable fun p : ℝ × Noise => lifetime b d p.2 c :=
    (measurable_lifetime_loc b d c).comp measurable_snd
  exact (h1.inter (measurableSet_le hbt measurable_fst)).inter
    (measurableSet_lt measurable_fst (hbt.add hlt))

private lemma measurable_encard_isAlive_uncurry (N₀ : ℕ) (b d : ℝ) :
    Measurable fun p : ℝ × Noise => {c | IsAlive N₀ b d p.2 p.1 c}.encard :=
  measurable_encard.comp (measurable_set_iff.2 fun c =>
    measurableSet_setOfPred.1 (measurableSet_isAlive_uncurry N₀ b d c))

private lemma hasLaw_negLog_unitInterval {r : ℝ} (hr : 0 < r) :
    HasLaw (fun x : I => -Real.log (x : ℝ) / r) (expMeasure r) (volume : Measure I) := by
  have := isProbabilityMeasure_expMeasure hr
  have hm : Measurable fun x : I => -Real.log (x : ℝ) / r :=
    ((Real.measurable_log.comp measurable_subtype_coe).neg).div_const _
  refine ⟨hm.aemeasurable, Measure.ext_of_Iic _ _ fun y => ?_⟩
  rw [Measure.map_apply hm measurableSet_Iic, ← ofReal_cdf, cdf_expMeasure_eq hr]
  by_cases hy : 0 ≤ y
  · simp only [hy, ↓reduceIte]
    have he0 : 0 < Real.exp (-(r * y)) := Real.exp_pos _
    have he1 : Real.exp (-(r * y)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    let e' : I := ⟨Real.exp (-(r * y)), he0.le, he1⟩
    have hsub1 : Ici e' ⊆ (fun x : I => -Real.log (x : ℝ) / r) ⁻¹' Iic y := by
      intro x hx
      have hx' : Real.exp (-(r * y)) ≤ (x : ℝ) := hx
      have hlog := (Real.le_log_iff_exp_le (he0.trans_le hx')).2 hx'
      change -Real.log (x : ℝ) / r ≤ y
      rw [div_le_iff₀ hr]; linarith
    have hsub2 : (fun x : I => -Real.log (x : ℝ) / r) ⁻¹' Iic y ⊆ Ici e' ∪ {0} := by
      intro x hx
      change -Real.log (x : ℝ) / r ≤ y at hx
      rcases eq_or_lt_of_le x.2.1 with h0 | hpos
      · exact Or.inr (Subtype.ext h0.symm)
      · refine Or.inl ?_
        change Real.exp (-(r * y)) ≤ (x : ℝ)
        rw [div_le_iff₀ hr] at hx
        exact (Real.le_log_iff_exp_le hpos).1 (by linarith)
    have h0 : (volume : Measure I) ({0} : Set I) = 0 := by
      rw [← Icc_self, unitInterval.volume_Icc _ _, sub_self, ENNReal.ofReal_zero]
    have hIci : (volume : Measure I) (Ici e') = ENNReal.ofReal (1 - Real.exp (-(r * y))) :=
      unitInterval.volume_Ici _
    apply le_antisymm
    · calc (volume : Measure I) ((fun x : I => -Real.log (x : ℝ) / r) ⁻¹' Iic y)
          ≤ (volume : Measure I) (Ici e' ∪ {0}) := measure_mono hsub2
        _ ≤ (volume : Measure I) (Ici e') + (volume : Measure I) ({0} : Set I) :=
          measure_union_le _ _
        _ = ENNReal.ofReal (1 - Real.exp (-(r * y))) := by rw [h0, add_zero, hIci]
    · rw [← hIci]; exact measure_mono hsub1
  · simp only [hy, ↓reduceIte, ENNReal.ofReal_zero]
    have hempty : (fun x : I => -Real.log (x : ℝ) / r) ⁻¹' Iic y = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_
      change -Real.log (x : ℝ) / r ≤ y at hx
      have : 0 ≤ -Real.log (x : ℝ) / r :=
        div_nonneg (neg_nonneg.2 (Real.log_nonpos x.2.1 x.2.2)) hr.le
      linarith
    rw [hempty, measure_empty]

private lemma integral_unitInterval_negLog {r : ℝ} (hr : 0 < r) {f : ℝ → ℝ}
    (hf : Measurable f) :
    ∫ u : I, f (-Real.log (u : ℝ) / r) ∂(volume : Measure I) =
      ∫ t in Ioi (0 : ℝ), r * Real.exp (-(r * t)) * f t := by
  have hcomp : (fun u : I => f (-Real.log (u : ℝ) / r)) =
      f ∘ (fun u : I => -Real.log (u : ℝ) / r) := rfl
  rw [hcomp, (hasLaw_negLog_unitInterval hr).integral_comp hf.aestronglyMeasurable]
  unfold expMeasure gammaMeasure gammaPDF
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun t => ENNReal.ofReal_lt_top)]
  rw [← integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ici]
  congr 1; funext t
  by_cases ht : 0 ≤ t
  · simp only [gammaPDFReal, ht, ↓reduceIte, mem_Ici, Set.indicator_of_mem, smul_eq_mul,
      Real.Gamma_one, div_one, sub_self, Real.rpow_zero, Real.rpow_one, mul_one]
    rw [ENNReal.toReal_ofReal (by positivity)]
  · simp only [gammaPDFReal, ht, ↓reduceIte, ENNReal.ofReal_zero, ENNReal.toReal_zero,
      zero_smul, mem_Ici, Set.indicator_of_notMem, not_false_eq_true]

private lemma integral_gronwall_zero {T C M : ℝ} (_hT : 0 ≤ T) (hC : 0 ≤ C) (hM : 0 ≤ M)
    {u : ℝ → ℝ} (hu_meas : Measurable u) (hu0 : ∀ t ∈ Icc 0 T, 0 ≤ u t)
    (huM : ∀ t ∈ Icc 0 T, u t ≤ M)
    (hle : ∀ t ∈ Icc 0 T, u t ≤ C * ∫ v in (0 : ℝ)..t, u v) :
    ∀ t ∈ Icc 0 T, u t = 0 := by
  have hiter : ∀ n : ℕ, ∀ t ∈ Icc 0 T, u t ≤ M * (C * t) ^ n / (n.factorial : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro t ht
      simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
      exact huM t ht
    | succ n ih =>
      intro t ht
      have hint1 : IntervalIntegrable u volume 0 t := by
        refine IntervalIntegrable.mono_fun (intervalIntegrable_const (c := M))
          hu_meas.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with v hv
        rw [uIoc_of_le ht.1] at hv
        have hvt : v ∈ Icc 0 T := ⟨hv.1.le, hv.2.trans ht.2⟩
        rw [Real.norm_eq_abs, abs_of_nonneg (hu0 v hvt), Real.norm_eq_abs, abs_of_nonneg hM]
        exact huM v hvt
      have hint2 : IntervalIntegrable (fun v => M * (C * v) ^ n / (n.factorial : ℝ)) volume 0 t :=
        ((continuous_const.mul ((continuous_const.mul continuous_id).pow n)).div_const _
          |>.intervalIntegrable 0 t)
      have hmono : ∫ v in (0 : ℝ)..t, u v ≤
          ∫ v in (0 : ℝ)..t, M * (C * v) ^ n / (n.factorial : ℝ) :=
        intervalIntegral.integral_mono_on ht.1 hint1 hint2 fun v hv =>
          ih v ⟨hv.1, hv.2.trans ht.2⟩
      have hcalc : ∫ v in (0 : ℝ)..t, M * (C * v) ^ n / (n.factorial : ℝ) =
          M * C ^ n * t ^ (n + 1) / ((n + 1 : ℕ) * (n.factorial : ℝ)) := by
        have hrew : (fun v : ℝ => M * (C * v) ^ n / (n.factorial : ℝ)) =
            fun v => (M * C ^ n / (n.factorial : ℝ)) * v ^ n := by
          funext v; rw [mul_pow]; ring
        rw [hrew, intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n),
          sub_zero]
        have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
        push_cast
        field_simp [hfac, hn1]
      calc u t ≤ C * ∫ v in (0 : ℝ)..t, u v := hle t ht
        _ ≤ C * (M * C ^ n * t ^ (n + 1) / ((n + 1 : ℕ) * (n.factorial : ℝ))) := by
          rw [← hcalc]; exact mul_le_mul_of_nonneg_left hmono hC
        _ = M * (C * t) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
          rw [Nat.factorial_succ, mul_pow, pow_succ]
          push_cast
          ring
  intro t ht
  apply le_antisymm _ (hu0 t ht)
  have hlim : Tendsto (fun n : ℕ => M * (C * t) ^ n / (n.factorial : ℝ)) atTop (𝓝 0) := by
    have h1 := (Real.summable_pow_div_factorial (C * t)).tendsto_atTop_zero
    simpa [mul_div_assoc] using h1.const_mul M
  exact ge_of_tendsto' hlim fun n => hiter n t ht

private noncomputable def bdPGF (l₁ τ z : ℝ) : ℝ :=
  1 - l₁ * (1 - z) / (1 - (1 - l₁) * Real.exp (-(l₁ * τ)) - (1 - Real.exp (-(l₁ * τ))) * z)

private lemma bdPGF_denom_pos {l₁ τ z : ℝ} (hl₁0 : 0 < l₁) (hτ : 0 ≤ τ)
    (hz1 : z ≤ 1) :
    0 < 1 - (1 - l₁) * Real.exp (-(l₁ * τ)) - (1 - Real.exp (-(l₁ * τ))) * z := by
  have he : Real.exp (-(l₁ * τ)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hrew : 1 - (1 - l₁) * Real.exp (-(l₁ * τ)) - (1 - Real.exp (-(l₁ * τ))) * z =
      (1 - z) * (1 - Real.exp (-(l₁ * τ))) + l₁ * Real.exp (-(l₁ * τ)) := by ring
  rw [hrew]
  have h1 : 0 ≤ (1 - z) * (1 - Real.exp (-(l₁ * τ))) := by nlinarith
  have h2 : 0 < l₁ * Real.exp (-(l₁ * τ)) := mul_pos hl₁0 (Real.exp_pos _)
  linarith

private lemma bdPGF_mem_Icc {l₁ τ z : ℝ} (hl₁0 : 0 < l₁) (hl₁1 : l₁ ≤ 1) (hτ : 0 ≤ τ)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    bdPGF l₁ τ z ∈ Icc 0 1 := by
  have hD := bdPGF_denom_pos hl₁0 hτ hz1
  have he : Real.exp (-(l₁ * τ)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  constructor
  · unfold bdPGF
    rw [sub_nonneg, div_le_one hD]
    have hdiff : 1 - (1 - l₁) * Real.exp (-(l₁ * τ)) - (1 - Real.exp (-(l₁ * τ))) * z -
        l₁ * (1 - z) =
        (1 - l₁) * (1 - z) * (1 - Real.exp (-(l₁ * τ))) + l₁ * z * Real.exp (-(l₁ * τ)) := by
      ring
    have h1 : 0 ≤ (1 - l₁) * (1 - z) * (1 - Real.exp (-(l₁ * τ))) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have h2 : 0 ≤ l₁ * z * Real.exp (-(l₁ * τ)) := by positivity
    linarith
  · unfold bdPGF
    have hnum : 0 ≤ l₁ * (1 - z) := mul_nonneg hl₁0.le (by linarith)
    linarith [div_nonneg hnum hD.le]

private lemma bdPGF_integral_eq {l₁ τ z : ℝ} (hl₁0 : 0 < l₁) (hτ : 0 ≤ τ)
    (hz1 : z ≤ 1) :
    Real.exp ((2 - l₁) * τ) * bdPGF l₁ τ z =
      z + ∫ v in (0 : ℝ)..τ, Real.exp ((2 - l₁) * v) * ((1 - l₁) + bdPGF l₁ v z ^ 2) := by
  let F : ℝ → ℝ := fun v => Real.exp ((2 - l₁) * v) * bdPGF l₁ v z
  have hderiv : ∀ v ∈ uIcc 0 τ, HasDerivAt F
      (Real.exp ((2 - l₁) * v) * ((1 - l₁) + bdPGF l₁ v z ^ 2)) v := by
    intro v hv
    rw [uIcc_of_le hτ] at hv
    have hD := bdPGF_denom_pos hl₁0 hv.1 hz1
    let D : ℝ → ℝ := fun t =>
      1 - (1 - l₁) * Real.exp (-(l₁ * t)) - (1 - Real.exp (-(l₁ * t))) * z
    have hD_deriv : HasDerivAt D (l₁ * ((1 - l₁) - z) * Real.exp (-(l₁ * v))) v := by
      have hexp : HasDerivAt (fun t => Real.exp (-(l₁ * t)))
          (-(l₁ * Real.exp (-(l₁ * v)))) v := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using
          ((hasDerivAt_id v).const_mul l₁ |>.neg.exp)
      have h1 := ((hasDerivAt_const v (1 : ℝ)).sub (hexp.const_mul (1 - l₁))).sub
        (((hasDerivAt_const v (1 : ℝ)).sub hexp).mul_const z)
      convert h1 using 1
      ring
    have hψ_deriv : HasDerivAt (fun t => bdPGF l₁ t z)
        (bdPGF l₁ v z ^ 2 - (2 - l₁) * bdPGF l₁ v z + (1 - l₁)) v := by
      have h1 : HasDerivAt (fun t => 1 - l₁ * (1 - z) / D t)
          (0 - -(l₁ * (1 - z) * (l₁ * ((1 - l₁) - z) * Real.exp (-(l₁ * v)))) / D v ^ 2) v :=
        (hasDerivAt_const v (1 : ℝ)).sub
          ((hasDerivAt_const v (l₁ * (1 - z))).div hD_deriv hD.ne' |>.congr_deriv (by ring))
      have heq_f : (fun t => bdPGF l₁ t z) = fun t => 1 - l₁ * (1 - z) / D t := rfl
      rw [heq_f]
      refine h1.congr_deriv ?_
      have hDne : D v ≠ 0 := hD.ne'
      change 0 - -(l₁ * (1 - z) * (l₁ * ((1 - l₁) - z) * Real.exp (-(l₁ * v)))) / D v ^ 2 =
        (1 - l₁ * (1 - z) / D v) ^ 2 - (2 - l₁) * (1 - l₁ * (1 - z) / D v) + (1 - l₁)
      field_simp [hDne]
      dsimp only [D]
      ring
    have hE_deriv : HasDerivAt (fun t => Real.exp ((2 - l₁) * t))
        ((2 - l₁) * Real.exp ((2 - l₁) * v)) v := by
      simpa [mul_comm] using ((hasDerivAt_id v).const_mul (2 - l₁)).exp
    have hprod := hE_deriv.mul hψ_deriv
    convert hprod using 1
    ring
  have hcont : ContinuousOn (fun v => Real.exp ((2 - l₁) * v) * ((1 - l₁) + bdPGF l₁ v z ^ 2))
      (uIcc 0 τ) := by
    refine ContinuousOn.mul (by fun_prop) (continuousOn_const.add (ContinuousOn.pow ?_ 2))
    refine continuousOn_const.sub (continuousOn_const.div (by fun_prop) fun v hv => ?_)
    rw [uIcc_of_le hτ] at hv
    exact (bdPGF_denom_pos hl₁0 hv.1 hz1).ne'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hF0 : F 0 = z := by
    simp only [F, mul_zero, neg_zero, Real.exp_zero, one_mul, mul_one, bdPGF, sub_self, zero_mul,
      sub_zero]
    have h1 : 1 - (1 - l₁) = l₁ := by ring
    rw [h1, mul_div_cancel_left₀ _ hl₁0.ne']
    ring
  change F τ = z + _
  linarith [hftc, hF0]

private lemma integral_enatPow_isAlive {l₁ τ z : ℝ} (hl₁0 : 0 < l₁) (hl₁1 : l₁ ≤ 1)
    (hτ : 0 ≤ τ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    ∫ ω, enatPow z {c | IsAlive 1 1 (1 - l₁) ω τ c}.encard ∂(noiseLaw 0) = bdPGF l₁ τ z := by
  have hbd : (0 : ℝ) < 1 + (1 - l₁) := by linarith
  have h12pos : (0 : ℝ) < 2 - l₁ := by linarith
  let φ : ℝ → ℝ := fun t =>
    ∫ ω, enatPow z {c | IsAlive 1 1 (1 - l₁) ω t c}.encard ∂(noiseLaw 0)
  have hφ_meas : Measurable φ := by
    have hm : Measurable fun p : ℝ × Noise =>
        enatPow z {c | IsAlive 1 1 (1 - l₁) p.2 p.1 c}.encard :=
      (Measurable.of_discrete (f := enatPow z)).comp
        (measurable_encard_isAlive_uncurry 1 1 (1 - l₁))
    exact hm.stronglyMeasurable.integral_prod_right.measurable
  have hφ_bounds : ∀ t, 0 ≤ φ t ∧ φ t ≤ 1 := fun t => by
    constructor
    · exact integral_nonneg fun ω => enatPow_nonneg hz0 _
    · calc φ t ≤ ∫ _, (1 : ℝ) ∂(noiseLaw 0) :=
          integral_mono_of_nonneg (ae_of_all _ fun ω => enatPow_nonneg hz0 _)
            (integrable_const 1) (ae_of_all _ fun ω => enatPow_le_one hz0 hz1 _)
        _ = 1 := by simp
  have hφ_eq : ∀ t, 0 ≤ t →
      Real.exp ((2 - l₁) * t) * φ t =
        z + ∫ v in (0 : ℝ)..t, Real.exp ((2 - l₁) * v) * ((1 - l₁) + φ v ^ 2) := by
    intro t ht
    let F : CellNoise × (Noise × Noise) → ℝ := fun q =>
      if t < -Real.log (q.1.1 : ℝ) / (1 + (1 - l₁)) then z
      else if (q.1.2.1 : ℝ) < 1 / (1 + (1 - l₁)) then
        enatPow z {c | IsAlive 1 1 (1 - l₁) q.2.1
            (t - -Real.log (q.1.1 : ℝ) / (1 + (1 - l₁))) c}.encard *
        enatPow z {c | IsAlive 1 1 (1 - l₁) q.2.2
            (t - -Real.log (q.1.1 : ℝ) / (1 + (1 - l₁))) c}.encard
      else 1
    have hcomp : (fun ω => enatPow z {c | IsAlive 1 1 (1 - l₁) ω t c}.encard) =
        F ∘ (fun ω => (ω (0, []), (rootShift false ω, rootShift true ω))) := by
      funext ω
      dsimp only [Function.comp_apply, F]
      rw [encard_isAlive_root_split hbd ht ω]
      unfold lifetime Divides
      split_ifs with h1 h2
      · rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, enatPow_coe, pow_one]
      · exact enatPow_add z _ _
      · rw [show (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) from rfl, enatPow_coe, pow_zero]
    have hF_meas : Measurable F := by
      have hmL : Measurable fun q : CellNoise × (Noise × Noise) =>
          -Real.log (q.1.1 : ℝ) / (1 + (1 - l₁)) :=
        (Real.measurable_log.comp (measurable_subtype_coe.comp
          (measurable_fst.comp measurable_fst))).neg.div_const _
      have hmV : Measurable fun q : CellNoise × (Noise × Noise) => (q.1.2.1 : ℝ) :=
        measurable_subtype_coe.comp (measurable_fst.comp (measurable_snd.comp measurable_fst))
      have hm1 : Measurable fun q : CellNoise × (Noise × Noise) =>
          enatPow z {c | IsAlive 1 1 (1 - l₁) q.2.1
            (t - -Real.log (q.1.1 : ℝ) / (1 + (1 - l₁))) c}.encard :=
        ((Measurable.of_discrete (f := enatPow z)).comp
          (measurable_encard_isAlive_uncurry 1 1 (1 - l₁))).comp
          ((measurable_const.sub hmL).prodMk (measurable_fst.comp measurable_snd))
      have hm2 : Measurable fun q : CellNoise × (Noise × Noise) =>
          enatPow z {c | IsAlive 1 1 (1 - l₁) q.2.2
            (t - -Real.log (q.1.1 : ℝ) / (1 + (1 - l₁))) c}.encard :=
        ((Measurable.of_discrete (f := enatPow z)).comp
          (measurable_encard_isAlive_uncurry 1 1 (1 - l₁))).comp
          ((measurable_const.sub hmL).prodMk (measurable_snd.comp measurable_snd))
      exact Measurable.ite (measurableSet_lt measurable_const hmL) measurable_const
        (Measurable.ite (measurableSet_lt hmV measurable_const) (hm1.mul hm2) measurable_const)
    have hF_int : Integrable F ((cellLaw 0).prod ((noiseLaw 0).prod (noiseLaw 0))) := by
      refine Integrable.of_bound hF_meas.aestronglyMeasurable 1 (ae_of_all _ fun q => ?_)
      dsimp only [F]
      rw [Real.norm_eq_abs]
      split_ifs
      · rw [abs_of_nonneg hz0]; exact hz1
      · rw [abs_of_nonneg (mul_nonneg (enatPow_nonneg hz0 _) (enatPow_nonneg hz0 _))]
        calc enatPow z _ * enatPow z _ ≤ 1 * 1 :=
            mul_le_mul (enatPow_le_one hz0 hz1 _) (enatPow_le_one hz0 hz1 _)
              (enatPow_nonneg hz0 _) zero_le_one
          _ = 1 := one_mul 1
      · norm_num
    have hsplit_meas : Measurable fun ω : Noise =>
        (ω (0, []), (rootShift false ω, rootShift true ω)) :=
      (measurable_pi_apply (0, [])).prodMk ((measurable_rootShift false).prodMk
        (measurable_rootShift true))
    have hmap : φ t = ∫ q, F q ∂((cellLaw 0).prod ((noiseLaw 0).prod (noiseLaw 0))) := by
      dsimp only [φ]
      rw [hcomp, ← map_noiseLaw_root_split 0,
        integral_map hsplit_meas.aemeasurable hF_meas.aestronglyMeasurable]
      rfl
    rw [hmap, integral_prod _ hF_int]
    have hinner : ∀ x : CellNoise,
        ∫ p : Noise × Noise, F (x, p) ∂((noiseLaw 0).prod (noiseLaw 0)) =
          if t < -Real.log (x.1 : ℝ) / (2 - l₁) then z
          else if (x.2.1 : ℝ) < 1 / (2 - l₁) then
            φ (t - -Real.log (x.1 : ℝ) / (2 - l₁)) ^ 2
          else 1 := by
      intro x
      have h12 : (1 : ℝ) + (1 - l₁) = 2 - l₁ := by ring
      dsimp only [F]
      rw [h12]
      split_ifs with h1 h2
      · simp
      · rw [integral_prod_mul (f := fun ω1 => enatPow z {c | IsAlive 1 1 (1 - l₁) ω1
              (t - -Real.log (x.1 : ℝ) / (2 - l₁)) c}.encard)
            (g := fun ω2 => enatPow z {c | IsAlive 1 1 (1 - l₁) ω2
              (t - -Real.log (x.1 : ℝ) / (2 - l₁)) c}.encard), sq]
      · simp
    simp_rw [hinner]
    unfold cellLaw
    have hcell_int : Integrable (fun x : CellNoise =>
        if t < -Real.log (x.1 : ℝ) / (2 - l₁) then z
        else if (x.2.1 : ℝ) < 1 / (2 - l₁) then
          φ (t - -Real.log (x.1 : ℝ) / (2 - l₁)) ^ 2
        else 1) ((volume : Measure I).prod ((volume : Measure I).prod (poissonMeasure 0))) := by
      refine Integrable.of_bound ?_ 1 (ae_of_all _ fun x => ?_)
      · have hm1 : Measurable fun x : CellNoise => -Real.log (x.1 : ℝ) / (2 - l₁) :=
          (Real.measurable_log.comp (measurable_subtype_coe.comp measurable_fst)).neg.div_const _
        have hm2 : Measurable fun x : CellNoise => (x.2.1 : ℝ) :=
          measurable_subtype_coe.comp (measurable_fst.comp measurable_snd)
        exact (Measurable.ite (measurableSet_lt measurable_const hm1) measurable_const
          (Measurable.ite (measurableSet_lt hm2 measurable_const)
            ((hφ_meas.comp (measurable_const.sub hm1)).pow_const 2)
            measurable_const)).aestronglyMeasurable
      · rw [Real.norm_eq_abs]
        split_ifs
        · rw [abs_of_nonneg hz0]; exact hz1
        · have hb := hφ_bounds (t - -Real.log (x.1 : ℝ) / (2 - l₁))
          rw [abs_of_nonneg (sq_nonneg _)]; nlinarith
        · norm_num
    rw [integral_prod _ hcell_int]
    have hv_int : ∀ u : I,
        ∫ y : I × ℕ, (if t < -Real.log (u : ℝ) / (2 - l₁) then z
          else if (y.1 : ℝ) < 1 / (2 - l₁) then
            φ (t - -Real.log (u : ℝ) / (2 - l₁)) ^ 2
          else 1) ∂((volume : Measure I).prod (poissonMeasure 0)) =
        if t < -Real.log (u : ℝ) / (2 - l₁) then z
        else (1 / (2 - l₁)) * φ (t - -Real.log (u : ℝ) / (2 - l₁)) ^ 2 +
          ((1 - l₁) / (2 - l₁)) := by
      intro u
      split_ifs with hu
      · simp
      · have hint_y : Integrable (fun y : I × ℕ =>
            if (y.1 : ℝ) < 1 / (2 - l₁) then φ (t - -Real.log (u : ℝ) / (2 - l₁)) ^ 2 else 1)
            ((volume : Measure I).prod (poissonMeasure 0)) := by
          refine Integrable.of_bound ?_ 1 (ae_of_all _ fun y => ?_)
          · exact (Measurable.ite (measurableSet_lt
              (measurable_subtype_coe.comp measurable_fst) measurable_const)
              measurable_const measurable_const).aestronglyMeasurable
          · rw [Real.norm_eq_abs]; split_ifs
            · have hb := hφ_bounds (t - -Real.log (u : ℝ) / (2 - l₁))
              rw [abs_of_nonneg (sq_nonneg _)]; nlinarith
            · norm_num
        rw [integral_prod _ hint_y]
        have hpo : (fun x : I => ∫ _ : ℕ, (if (x : ℝ) < 1 / (2 - l₁) then
              φ (t - -Real.log (u : ℝ) / (2 - l₁)) ^ 2 else 1) ∂(poissonMeasure 0)) =
            fun x : I => if (x : ℝ) < 1 / (2 - l₁) then
              φ (t - -Real.log (u : ℝ) / (2 - l₁)) ^ 2 else 1 := by
          funext x; rw [integral_const, probReal_univ, one_smul]
        rw [hpo]
        have hp0 : (0 : ℝ) ≤ 1 / (2 - l₁) := by positivity
        have hp1 : 1 / (2 - l₁) ≤ 1 := by rw [div_le_one h12pos]; linarith
        let pI : I := ⟨1 / (2 - l₁), hp0, hp1⟩
        let A : Set I := Iio pI
        have hA : MeasurableSet A := measurableSet_Iio
        have hrew : (fun v : I => if (v : ℝ) < 1 / (2 - l₁) then
            φ (t - -Real.log (u : ℝ) / (2 - l₁)) ^ 2 else 1) =
            fun v => A.indicator (fun _ => φ (t - -Real.log (u : ℝ) / (2 - l₁)) ^ 2) v +
              Aᶜ.indicator (fun _ => (1 : ℝ)) v := by
          funext v
          by_cases hv : v ∈ A
          · have hv' : (v : ℝ) < 1 / (2 - l₁) := hv
            simp only [hv, hv', ↓reduceIte, Set.indicator_of_mem, mem_compl_iff, not_true_eq_false,
              not_false_eq_true, Set.indicator_of_notMem, add_zero]
          · have hv' : ¬ (v : ℝ) < 1 / (2 - l₁) := hv
            simp only [hv, hv', ↓reduceIte, not_false_eq_true, Set.indicator_of_notMem,
              mem_compl_iff, Set.indicator_of_mem, zero_add]
        rw [hrew, integral_add
          ((integrable_const _).indicator hA) ((integrable_const _).indicator hA.compl),
          integral_indicator_const _ hA, integral_indicator_const _ hA.compl,
          smul_eq_mul, smul_eq_mul, mul_one]
        have hvolA : (volume : Measure I).real A = 1 / (2 - l₁) := by
          rw [Measure.real, unitInterval.volume_Iio pI, ENNReal.toReal_ofReal hp0]
        have hvolAc : (volume : Measure I).real Aᶜ = (1 - l₁) / (2 - l₁) := by
          rw [probReal_compl_eq_one_sub hA, hvolA]
          field_simp [h12pos.ne']; ring
        rw [hvolA, hvolAc]
    simp_rw [hv_int]
    have hf_meas : Measurable fun s : ℝ =>
        if t < s then z else (1 / (2 - l₁)) * φ (t - s) ^ 2 + (1 - l₁) / (2 - l₁) :=
      Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
        (((hφ_meas.comp (measurable_const.sub measurable_id)).pow_const 2).const_mul _
          |>.add_const _)
    rw [integral_unitInterval_negLog h12pos hf_meas]
    have hsplit_Ioi : Ioi (0 : ℝ) = Ioc 0 t ∪ Ioi t := (Ioc_union_Ioi_eq_Ioi ht).symm
    have hdisj_Ioi : Disjoint (Ioc (0 : ℝ) t) (Ioi t) := Ioc_disjoint_Ioi_same
    have hint_Ioc : IntegrableOn (fun s => (2 - l₁) * Real.exp (-((2 - l₁) * s)) *
        (if t < s then z else (1 / (2 - l₁)) * φ (t - s) ^ 2 + (1 - l₁) / (2 - l₁)))
        (Ioc 0 t) volume := by
      refine Integrable.of_bound ?_ (2 - l₁) ?_
      · exact ((measurable_const.mul (Real.measurable_exp.comp
          (measurable_id.const_mul (2 - l₁)).neg)).mul hf_meas).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hexp : Real.exp (-((2 - l₁) * s)) ≤ 1 :=
          Real.exp_le_one_iff.2 (by nlinarith [hs.1, h12pos])
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos h12pos, abs_of_pos (Real.exp_pos _)]
        have h1 : |if t < s then z else (1 / (2 - l₁)) * φ (t - s) ^ 2 + (1 - l₁) / (2 - l₁)| ≤
            1 := by
          have hb := hφ_bounds (t - s)
          split_ifs
          · rw [abs_of_nonneg hz0]; exact hz1
          · have hnn : 0 ≤ (1 / (2 - l₁)) * φ (t - s) ^ 2 + (1 - l₁) / (2 - l₁) := by
              have : 0 ≤ 1 - l₁ := by linarith
              positivity
            rw [abs_of_nonneg hnn]
            have hsq : φ (t - s) ^ 2 ≤ 1 := by nlinarith
            calc (1 / (2 - l₁)) * φ (t - s) ^ 2 + (1 - l₁) / (2 - l₁)
                ≤ (1 / (2 - l₁)) * 1 + (1 - l₁) / (2 - l₁) := by gcongr
              _ = 1 := by field_simp [h12pos.ne']; ring
        have h2 : (2 - l₁) * Real.exp (-((2 - l₁) * s)) ≤ 2 - l₁ := by nlinarith
        have h3 : (2 - l₁) * Real.exp (-((2 - l₁) * s)) *
            |if t < s then z else (1 / (2 - l₁)) * φ (t - s) ^ 2 + (1 - l₁) / (2 - l₁)| ≤
            (2 - l₁) * Real.exp (-((2 - l₁) * s)) * 1 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        linarith
    have hint_Ioi : IntegrableOn (fun s => (2 - l₁) * Real.exp (-((2 - l₁) * s)) *
        (if t < s then z else (1 / (2 - l₁)) * φ (t - s) ^ 2 + (1 - l₁) / (2 - l₁)))
        (Ioi t) volume := by
      have hcongr : Set.EqOn (fun s => (2 - l₁) * Real.exp (-((2 - l₁) * s)) *
          (if t < s then z else (1 / (2 - l₁)) * φ (t - s) ^ 2 + (1 - l₁) / (2 - l₁)))
          (fun s => ((2 - l₁) * z) * Real.exp (-(2 - l₁) * s)) (Ioi t) := by
        intro s hs; simp only [mem_Ioi.mp hs, ↓reduceIte, neg_mul]; ring
      rw [integrableOn_congr_fun hcongr measurableSet_Ioi]
      exact (integrableOn_exp_mul_Ioi (by linarith : -(2 - l₁) < 0) t).const_mul _
    rw [hsplit_Ioi, setIntegral_union hdisj_Ioi measurableSet_Ioi hint_Ioc hint_Ioi]
    have htail : ∫ s in Ioi t, (2 - l₁) * Real.exp (-((2 - l₁) * s)) *
        (if t < s then z else (1 / (2 - l₁)) * φ (t - s) ^ 2 + (1 - l₁) / (2 - l₁)) =
        z * Real.exp (-((2 - l₁) * t)) := by
      rw [setIntegral_congr_fun measurableSet_Ioi (g := fun s =>
          ((2 - l₁) * z) * Real.exp (-(2 - l₁) * s)) (fun s hs => by
            simp only [mem_Ioi.mp hs, ↓reduceIte, neg_mul]; ring)]
      rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -(2 - l₁) < 0) t]
      field_simp [h12pos.ne']
    have hhead : ∫ s in Ioc 0 t, (2 - l₁) * Real.exp (-((2 - l₁) * s)) *
        (if t < s then z else (1 / (2 - l₁)) * φ (t - s) ^ 2 + (1 - l₁) / (2 - l₁)) =
        ∫ s in (0 : ℝ)..t, Real.exp (-((2 - l₁) * s)) * ((1 - l₁) + φ (t - s) ^ 2) := by
      rw [← intervalIntegral.integral_of_le ht]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with s hs
      rw [uIoc_of_le ht] at hs
      simp only [not_lt.mpr hs.2, ↓reduceIte]
      field_simp [h12pos.ne']
      ring
    rw [htail, hhead]
    have hsub : ∫ s in (0 : ℝ)..t, Real.exp (-((2 - l₁) * s)) * ((1 - l₁) + φ (t - s) ^ 2) =
        Real.exp (-((2 - l₁) * t)) *
          ∫ v in (0 : ℝ)..t, Real.exp ((2 - l₁) * v) * ((1 - l₁) + φ v ^ 2) := by
      have hc := intervalIntegral.integral_comp_sub_left
        (f := fun v => Real.exp (-((2 - l₁) * (t - v))) * ((1 - l₁) + φ v ^ 2))
        (a := (0 : ℝ)) (b := t) t
      simp only [sub_self, sub_zero, sub_sub_cancel] at hc
      rw [hc, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun v _ => ?_
      rw [← mul_assoc, ← Real.exp_add]
      congr 2; ring
    rw [hsub, mul_add, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul,
      mul_comm (Real.exp ((2 - l₁) * t)) (z * _), mul_assoc, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, mul_one, add_comm]
  let u : ℝ → ℝ := fun t => Real.exp ((2 - l₁) * t) * |φ t - bdPGF l₁ t z|
  have hu_meas : Measurable u := by
    refine (Real.measurable_exp.comp (measurable_id.const_mul _)).mul
      (continuous_abs.measurable.comp (hφ_meas.sub ?_))
    unfold bdPGF
    fun_prop
  have hu_zero : u τ = 0 := by
    refine integral_gronwall_zero (M := Real.exp ((2 - l₁) * τ) * 2) hτ (by norm_num : (0 : ℝ) ≤ 2)
      (mul_nonneg (Real.exp_pos ((2 - l₁) * τ)).le (by norm_num : (0 : ℝ) ≤ 2)) hu_meas
      (fun t _ => mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
      (fun t ht => ?_) (fun t ht => ?_) τ ⟨hτ, le_rfl⟩
    · have h1 := hφ_bounds t
      have h2 := bdPGF_mem_Icc hl₁0 hl₁1 ht.1 hz0 hz1
      have habs : |φ t - bdPGF l₁ t z| ≤ 2 := by
        rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      have hexp : Real.exp ((2 - l₁) * t) ≤ Real.exp ((2 - l₁) * τ) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 (by linarith))
      exact mul_le_mul hexp habs (abs_nonneg _) (Real.exp_pos _).le
    · have hdiff : Real.exp ((2 - l₁) * t) * (φ t - bdPGF l₁ t z) =
          ∫ v in (0 : ℝ)..t, Real.exp ((2 - l₁) * v) * (φ v ^ 2 - bdPGF l₁ v z ^ 2) := by
        have h1 := hφ_eq t ht.1
        have h2 := bdPGF_integral_eq hl₁0 ht.1 hz1
        have hint1 : IntervalIntegrable
            (fun v => Real.exp ((2 - l₁) * v) * ((1 - l₁) + φ v ^ 2)) volume 0 t := by
          refine IntervalIntegrable.mono_fun
            (intervalIntegrable_const (c := Real.exp ((2 - l₁) * t) * 2))
            ((Real.measurable_exp.comp (measurable_id.const_mul _)).mul
              (measurable_const.add (hφ_meas.pow_const 2))).aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem measurableSet_uIoc] with v hv
          rw [uIoc_of_le ht.1] at hv
          have hb := hφ_bounds v
          have hnn : 0 ≤ Real.exp ((2 - l₁) * v) * ((1 - l₁) + φ v ^ 2) := by
            have : 0 ≤ 1 - l₁ := by linarith
            positivity
          rw [Real.norm_eq_abs, abs_of_nonneg hnn, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (by norm_num))]
          exact mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hv.2 (by linarith)))
            (by nlinarith) (add_nonneg (by linarith) (sq_nonneg _)) (Real.exp_pos _).le
        have hint2 : IntervalIntegrable
            (fun v => Real.exp ((2 - l₁) * v) * ((1 - l₁) + bdPGF l₁ v z ^ 2)) volume 0 t := by
          refine ContinuousOn.intervalIntegrable ?_
          refine ContinuousOn.mul (by fun_prop) (continuousOn_const.add (ContinuousOn.pow ?_ 2))
          refine continuousOn_const.sub (continuousOn_const.div (by fun_prop) fun v hv => ?_)
          rw [uIcc_of_le ht.1] at hv
          exact (bdPGF_denom_pos hl₁0 hv.1 hz1).ne'
        have hsub := intervalIntegral.integral_sub hint1 hint2
        have hrew : (fun v => Real.exp ((2 - l₁) * v) * ((1 - l₁) + φ v ^ 2) -
            Real.exp ((2 - l₁) * v) * ((1 - l₁) + bdPGF l₁ v z ^ 2)) =
            fun v => Real.exp ((2 - l₁) * v) * (φ v ^ 2 - bdPGF l₁ v z ^ 2) := by
          funext v; ring
        rw [hrew] at hsub
        linarith
      have habs : u t = |∫ v in (0 : ℝ)..t,
          Real.exp ((2 - l₁) * v) * (φ v ^ 2 - bdPGF l₁ v z ^ 2)| := by
        dsimp only [u]
        rw [← abs_of_pos (Real.exp_pos ((2 - l₁) * t)), ← abs_mul, hdiff]
      rw [habs]
      calc |∫ v in (0 : ℝ)..t, Real.exp ((2 - l₁) * v) * (φ v ^ 2 - bdPGF l₁ v z ^ 2)|
          ≤ ∫ v in (0 : ℝ)..t, |Real.exp ((2 - l₁) * v) * (φ v ^ 2 - bdPGF l₁ v z ^ 2)| :=
            intervalIntegral.abs_integral_le_integral_abs ht.1
        _ ≤ ∫ v in (0 : ℝ)..t, 2 * u v := by
            refine intervalIntegral.integral_mono_on ht.1 ?_ ?_ fun v hv => ?_
            · refine IntervalIntegrable.abs ?_
              refine IntervalIntegrable.mono_fun
                (intervalIntegrable_const (c := Real.exp ((2 - l₁) * t) * 2))
                ((Real.measurable_exp.comp (measurable_id.const_mul _)).mul
                  ((hφ_meas.pow_const 2).sub (by unfold bdPGF; fun_prop))).aestronglyMeasurable ?_
              filter_upwards [ae_restrict_mem measurableSet_uIoc] with v hv
              rw [uIoc_of_le ht.1] at hv
              have h1 := hφ_bounds v
              have h2 := bdPGF_mem_Icc hl₁0 hl₁1 hv.1.le hz0 hz1
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
                Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (by norm_num))]
              exact mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hv.2 (by linarith)))
                (by rw [abs_le]; constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2])
                (abs_nonneg _) (Real.exp_pos _).le
            · refine IntervalIntegrable.const_mul ?_ 2
              refine IntervalIntegrable.mono_fun
                (intervalIntegrable_const (c := Real.exp ((2 - l₁) * t) * 2))
                hu_meas.aestronglyMeasurable ?_
              filter_upwards [ae_restrict_mem measurableSet_uIoc] with v hv
              rw [uIoc_of_le ht.1] at hv
              have h1 := hφ_bounds v
              have h2 := bdPGF_mem_Icc hl₁0 hl₁1 hv.1.le hz0 hz1
              rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)),
                Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (by norm_num))]
              exact mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hv.2 (by linarith)))
                (by rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2])
                (abs_nonneg _) (Real.exp_pos _).le
            · have h1 := hφ_bounds v
              have h2 := bdPGF_mem_Icc hl₁0 hl₁1 hv.1 hz0 hz1
              rw [abs_mul, abs_of_pos (Real.exp_pos _), sq_sub_sq, abs_mul]
              have hsum : |φ v + bdPGF l₁ v z| ≤ 2 := by
                rw [abs_of_nonneg (by linarith [h1.1, h2.1])]; linarith [h1.2, h2.2]
              dsimp only [u]
              calc Real.exp ((2 - l₁) * v) * (|φ v + bdPGF l₁ v z| * |φ v - bdPGF l₁ v z|)
                  ≤ Real.exp ((2 - l₁) * v) * (2 * |φ v - bdPGF l₁ v z|) := by gcongr
                _ = 2 * (Real.exp ((2 - l₁) * v) * |φ v - bdPGF l₁ v z|) := by ring
        _ = 2 * ∫ v in (0 : ℝ)..t, u v := intervalIntegral.integral_const_mul _ _
  have habs0 : |φ τ - bdPGF l₁ τ z| = 0 :=
    (mul_eq_zero.mp hu_zero).resolve_left (Real.exp_pos _).ne'
  exact sub_eq_zero.mp (abs_eq_zero.mp habs0)

private lemma ae_finite_isAlive_bd {l₁ τ : ℝ} (hl₁0 : 0 < l₁) (hl₁1 : l₁ ≤ 1) (hτ : 0 ≤ τ) :
    ∀ᵐ ω ∂(noiseLaw 0), {c | IsAlive 1 1 (1 - l₁) ω τ c}.Finite := by
  let S : Set Noise := {ω | {c | IsAlive 1 1 (1 - l₁) ω τ c}.Finite}
  have hS_meas : MeasurableSet S := by
    have h1 : S = (fun ω => {c | IsAlive 1 1 (1 - l₁) ω τ c}.encard) ⁻¹' {a : ℕ∞ | a ≠ ⊤} := by
      ext ω; simp [S]
    rw [h1]
    exact (MeasurableSet.of_discrete).preimage
      ((measurable_encard_isAlive_uncurry 1 1 (1 - l₁)).comp
        (measurable_const.prodMk measurable_id))
  have hz_lim : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [Function.comp_def, Nat.cast_add, add_assoc, one_add_one_eq_two] using
        h1.comp (tendsto_add_atTop_nat 1)
    simpa using tendsto_const_nhds.sub h0
  have hlim_lhs : Tendsto (fun n : ℕ =>
      ∫ ω, enatPow (1 - 1 / ((n : ℝ) + 2))
        {c | IsAlive 1 1 (1 - l₁) ω τ c}.encard ∂(noiseLaw 0))
      atTop (𝓝 (∫ ω, S.indicator (1 : Noise → ℝ) ω ∂(noiseLaw 0))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_
      (integrable_const 1) ?_ ?_
    · intro n
      refine ((Measurable.of_discrete (f := enatPow (1 - 1 / ((n : ℝ) + 2)))).comp
        ((measurable_encard_isAlive_uncurry 1 1 (1 - l₁)).comp
          (measurable_const.prodMk measurable_id))).aestronglyMeasurable
    · intro n
      refine ae_of_all _ fun ω => ?_
      have h0 : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := by
        rw [sub_nonneg, div_le_one (by positivity)]; linarith
      have h1 : 1 - 1 / ((n : ℝ) + 2) ≤ 1 := by
        have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 2) := by positivity
        linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (enatPow_nonneg h0 _)]
      exact enatPow_le_one h0 h1 _
    · refine ae_of_all _ fun ω => ?_
      by_cases hω : ω ∈ S
      · rw [Set.indicator_of_mem hω, Pi.one_apply]
        cases hcard : {c | IsAlive 1 1 (1 - l₁) ω τ c}.encard with
        | top => exfalso; exact (Set.encard_ne_top_iff.mpr hω) hcard
        | coe k =>
          simp only [enatPow_coe]
          simpa using hz_lim.pow k
      · rw [Set.indicator_of_notMem hω]
        have htop : {c | IsAlive 1 1 (1 - l₁) ω τ c}.encard = ⊤ := by
          by_contra hne; exact hω (Set.encard_ne_top_iff.mp hne)
        simp only [htop, enatPow_top]
        exact tendsto_const_nhds
  have hlim_rhs : Tendsto (fun n : ℕ => bdPGF l₁ τ (1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 1) := by
    have hcont : ContinuousAt (fun z => bdPGF l₁ τ z) 1 := by
      unfold bdPGF
      refine ContinuousAt.sub continuousAt_const (ContinuousAt.div (by fun_prop) (by fun_prop) ?_)
      exact (bdPGF_denom_pos hl₁0 hτ le_rfl).ne'
    have hval : bdPGF l₁ τ 1 = 1 := by simp [bdPGF]
    have hcomp := hcont.tendsto.comp hz_lim
    simpa [Function.comp_def, hval] using hcomp
  have heq : (fun n : ℕ =>
      ∫ ω, enatPow (1 - 1 / ((n : ℝ) + 2)) {c | IsAlive 1 1 (1 - l₁) ω τ c}.encard ∂(noiseLaw 0)) =
      fun n : ℕ => bdPGF l₁ τ (1 - 1 / ((n : ℝ) + 2)) := by
    funext n
    have h0 : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := by
      rw [sub_nonneg, div_le_one (by positivity)]; linarith
    have h1 : 1 - 1 / ((n : ℝ) + 2) ≤ 1 := by
      have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 2) := by positivity
      linarith
    exact integral_enatPow_isAlive hl₁0 hl₁1 hτ h0 h1
  have hint_one : ∫ ω, S.indicator (1 : Noise → ℝ) ω ∂(noiseLaw 0) = 1 := by
    rw [heq] at hlim_lhs
    exact tendsto_nhds_unique hlim_lhs hlim_rhs
  rw [integral_indicator_one hS_meas] at hint_one
  have hmeas_one : (noiseLaw 0) S = 1 := by
    have hne : (noiseLaw 0) S ≠ ⊤ := measure_ne_top _ _
    rw [Measure.real, ← ENNReal.toReal_one] at hint_one
    exact (ENNReal.toReal_eq_toReal_iff' hne ENNReal.one_ne_top).mp hint_one
  rw [ae_iff]
  have hcompl := prob_compl_eq_one_sub (μ := noiseLaw 0) hS_meas
  rw [hmeas_one, tsub_self] at hcompl
  exact hcompl

private lemma integral_exp_neg_popSize {l₁ τ θ : ℝ} (hl₁0 : 0 < l₁) (hl₁1 : l₁ ≤ 1)
    (hτ : 0 ≤ τ) (hθ : 0 ≤ θ) :
    ∫ ω, Real.exp (-(θ * (popSize 1 1 (1 - l₁) τ ω : ℝ))) ∂(noiseLaw 0) =
      bdPGF l₁ τ (Real.exp (-θ)) := by
  have hz0 : 0 ≤ Real.exp (-θ) := (Real.exp_pos _).le
  have hz1 : Real.exp (-θ) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hθ)
  rw [← integral_enatPow_isAlive hl₁0 hl₁1 hτ hz0 hz1]
  refine integral_congr_ae ?_
  filter_upwards [ae_finite_isAlive_bd hl₁0 hl₁1 hτ] with ω hω
  rw [← hω.cast_ncard_eq]
  simp only [enatPow_coe, popSize, ← Real.exp_nat_mul]
  congr 1; ring

/-! ### Section 2: Campbell exponential formula for `arrivalLaw` and `founderSum` -/

private noncomputable def arrT (j : ℕ) (e : ℕ → ℝ) : ℝ :=
  PoissonProcess.arrivalTime (fun k (e : ℕ → ℝ) => e k) j e

private noncomputable def arrCount (T : ℝ≥0) (e : ℕ → ℝ) : ℕ :=
  PoissonProcess.count (fun k (e : ℕ → ℝ) => e k) T e

private lemma hasLaw_arrivalLaw_coord (i : ℕ) :
    HasLaw (fun e : ℕ → ℝ => e i) (expMeasure ((1 : ℝ≥0) : ℝ)) arrivalLaw := by
  have := isProbabilityMeasure_expMeasure (one_pos : (0 : ℝ) < 1)
  refine ⟨(measurable_pi_apply i).aemeasurable, ?_⟩
  unfold arrivalLaw
  simpa using Measure.infinitePi_map_eval (fun _ : ℕ => expMeasure (1 : ℝ)) i

private lemma iIndepFun_arrivalLaw :
    iIndepFun (fun i (e : ℕ → ℝ) => e i) arrivalLaw := by
  have := isProbabilityMeasure_expMeasure (one_pos : (0 : ℝ) < 1)
  unfold arrivalLaw
  exact iIndepFun_infinitePi (P := fun _ : ℕ => expMeasure (1 : ℝ)) (X := fun _ x => x)
    (fun _ => measurable_id)

private lemma measurable_arrT (j : ℕ) : Measurable (arrT j) := by
  unfold arrT PoissonProcess.arrivalTime
  exact Finset.measurable_sum _ fun k _ => measurable_pi_apply k

private lemma measurable_arrCount (T : ℝ≥0) : Measurable (arrCount T) := by
  unfold arrCount PoissonProcess.count
  exact measurable_ncard.comp (measurable_set_iff.2 fun n =>
    measurableSet_setOfPred.1 (measurableSet_le (measurable_arrT (n + 1)) measurable_const))

private lemma ae_arrivalLaw_pos : ∀ᵐ e ∂arrivalLaw, ∀ k : ℕ, 0 < e k :=
  PoissonProcess.ae_interarrival_pos one_pos hasLaw_arrivalLaw_coord

private lemma lintegral_prod_arrivalTime_exp (T : ℝ≥0) {g : ℝ → ℝ} (hg : Continuous g)
    (hg0 : ∀ s, 0 ≤ g s) :
    ∫⁻ e, ∏ j : Fin (arrCount T e), ENNReal.ofReal (g (arrT (j + 1) e)) ∂arrivalLaw =
      ENNReal.ofReal (Real.exp (-((T : ℝ) - ∫ s in (0 : ℝ)..(T : ℝ), g s))) := by
  have hpart : (univ : Set (ℕ → ℝ)) = ⋃ n : ℕ, {e | arrCount T e = n} := by
    ext e; simp
  have hmeas_n : ∀ n : ℕ, MeasurableSet {e | arrCount T e = n} := fun n =>
    (measurable_arrCount T) (MeasurableSet.singleton n)
  have hdisj : Pairwise fun m n : ℕ => Disjoint {e : ℕ → ℝ | arrCount T e = m}
      {e : ℕ → ℝ | arrCount T e = n} := by
    intro m n hmn
    rw [Set.disjoint_left]
    rintro e hm hn
    exact hmn (hm.symm.trans hn)
  rw [← setLIntegral_univ, hpart, lintegral_iUnion hmeas_n hdisj]
  have hterm : ∀ n : ℕ,
      ∫⁻ e in {e | arrCount T e = n},
          ∏ j : Fin (arrCount T e), ENNReal.ofReal (g (arrT (j + 1) e)) ∂arrivalLaw =
        ENNReal.ofReal (Real.exp (-(1 * (T : ℝ))) * (1 : ℝ) ^ n *
          (∫ s in (0 : ℝ)..(T : ℝ), g s) ^ n / (n.factorial : ℝ)) := by
    intro n
    have hcongr : ∀ e ∈ {e | arrCount T e = n},
        (∏ j : Fin (arrCount T e), ENNReal.ofReal (g (arrT (j + 1) e))) =
          ∏ j : Fin n, ENNReal.ofReal (g (arrT (j + 1) e)) := by
      intro e he
      change arrCount T e = n at he
      rw [he]
    rw [setLIntegral_congr_fun (hmeas_n n) hcongr]
    exact PoissonProcess.setLIntegral_prod_arrivalTime one_pos hasLaw_arrivalLaw_coord
      iIndepFun_arrivalLaw hg hg0 T n
  simp_rw [hterm]
  have hI0 : 0 ≤ ∫ s in (0 : ℝ)..(T : ℝ), g s :=
    intervalIntegral.integral_nonneg T.coe_nonneg fun s _ => hg0 s
  have hsum : HasSum (fun n : ℕ => Real.exp (-(1 * (T : ℝ))) * (1 : ℝ) ^ n *
      (∫ s in (0 : ℝ)..(T : ℝ), g s) ^ n / (n.factorial : ℝ))
      (Real.exp (-((T : ℝ) - ∫ s in (0 : ℝ)..(T : ℝ), g s))) := by
    have hexp : HasSum (fun n : ℕ => (∫ s in (0 : ℝ)..(T : ℝ), g s) ^ n / (n.factorial : ℝ))
        (Real.exp (∫ s in (0 : ℝ)..(T : ℝ), g s)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (∫ s in (0 : ℝ)..(T : ℝ), g s)
    have hmul := hexp.mul_left (Real.exp (-(T : ℝ)))
    convert hmul using 1
    · funext n; simp only [one_mul, one_pow, mul_one, mul_div_assoc]
    · rw [← Real.exp_add]; congr 1; ring
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum.summable, hsum.tsum_eq]

private lemma ae_arrivalLaw_linear_lower :
    ∀ᵐ e ∂arrivalLaw, ∀ᶠ j : ℕ in atTop, ((j : ℝ) + 1) / 2 < arrT (j + 1) e := by
  have hsum : ∑' j : ℕ, arrivalLaw {e | arrT (j + 1) e ≤ ((j : ℝ) + 1) / 2} ≠ ⊤ := by
    have hle : ∀ j : ℕ, arrivalLaw {e | arrT (j + 1) e ≤ ((j : ℝ) + 1) / 2} ≤
        ENNReal.ofReal ((Real.exp (1 / 2) / 2) ^ (j + 1)) := by
      intro j
      have hmarkov : arrivalLaw {e | arrT (j + 1) e ≤ ((j : ℝ) + 1) / 2} ≤
          ENNReal.ofReal (Real.exp (((j : ℝ) + 1) / 2)) *
            ∫⁻ e, ENNReal.ofReal (Real.exp (-arrT (j + 1) e)) ∂arrivalLaw := by
        have hsub : ∀ e : ℕ → ℝ,
            ({e | arrT (j + 1) e ≤ ((j : ℝ) + 1) / 2}).indicator (1 : (ℕ → ℝ) → ℝ≥0∞) e ≤
              ENNReal.ofReal (Real.exp (((j : ℝ) + 1) / 2)) *
                ENNReal.ofReal (Real.exp (-arrT (j + 1) e)) := by
          intro e
          by_cases he : arrT (j + 1) e ≤ ((j : ℝ) + 1) / 2
          · rw [Set.indicator_of_mem he, Pi.one_apply, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
              ← Real.exp_add]
            exact ENNReal.one_le_ofReal.mpr (Real.one_le_exp (by linarith))
          · rw [Set.indicator_of_notMem he]; exact bot_le
        calc arrivalLaw {e | arrT (j + 1) e ≤ ((j : ℝ) + 1) / 2}
            = ∫⁻ e, ({e | arrT (j + 1) e ≤ ((j : ℝ) + 1) / 2}).indicator 1 e ∂arrivalLaw :=
              (lintegral_indicator_one (measurableSet_le (measurable_arrT (j + 1))
                measurable_const)).symm
          _ ≤ ∫⁻ e, ENNReal.ofReal (Real.exp (((j : ℝ) + 1) / 2)) *
                ENNReal.ofReal (Real.exp (-arrT (j + 1) e)) ∂arrivalLaw := lintegral_mono hsub
          _ = _ := lintegral_const_mul _ (Real.measurable_exp.comp
                (measurable_arrT (j + 1)).neg).ennreal_ofReal
      have hexp_int : ∫⁻ e, ENNReal.ofReal (Real.exp (-arrT (j + 1) e)) ∂arrivalLaw =
          ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + 1)) := by
        have hprod : (fun e : ℕ → ℝ => ENNReal.ofReal (Real.exp (-arrT (j + 1) e))) =
            fun e => ∏ k ∈ Finset.range (j + 1), ENNReal.ofReal (Real.exp (-e k)) := by
          funext e
          unfold arrT PoissonProcess.arrivalTime
          rw [← Finset.sum_neg_distrib, Real.exp_sum,
            ENNReal.ofReal_prod_of_nonneg (fun k _ => (Real.exp_pos _).le)]
        rw [hprod]
        have hind_exp : iIndepFun (fun k (e : ℕ → ℝ) => ENNReal.ofReal (Real.exp (-e k)))
            arrivalLaw :=
          iIndepFun_arrivalLaw.comp (fun _ x => ENNReal.ofReal (Real.exp (-x)))
            (fun _ => (Real.measurable_exp.comp measurable_neg).ennreal_ofReal)
        rw [lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.range (j + 1)) _ hind_exp
          (fun k => (Real.measurable_exp.comp (measurable_pi_apply k).neg).ennreal_ofReal)]
        have h1 : ∀ k : ℕ, ∫⁻ e, ENNReal.ofReal (Real.exp (-e k)) ∂arrivalLaw =
            ENNReal.ofReal (1 / 2 : ℝ) := fun k => by
          have hmeas_exp : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (-x)) :=
            (Real.measurable_exp.comp measurable_neg).ennreal_ofReal
          have hmap_k : ∫⁻ e, ENNReal.ofReal (Real.exp (-e k)) ∂arrivalLaw =
              ∫⁻ x, ENNReal.ofReal (Real.exp (-x)) ∂(expMeasure (1 : ℝ)) := by
            have hlaw_k : arrivalLaw.map (fun e : ℕ → ℝ => e k) = expMeasure (1 : ℝ) := by
              simpa using (hasLaw_arrivalLaw_coord k).map_eq
            rw [← hlaw_k, lintegral_map hmeas_exp (measurable_pi_apply k)]
          rw [hmap_k]
          unfold expMeasure gammaMeasure gammaPDF
          rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hmeas_exp]
          change ∫⁻ x : ℝ, ENNReal.ofReal (gammaPDFReal 1 1 x) *
            ENNReal.ofReal (Real.exp (-x)) ∂volume = ENNReal.ofReal (1 / 2 : ℝ)
          have hrew : (fun x : ℝ => ENNReal.ofReal (gammaPDFReal 1 1 x) *
                ENNReal.ofReal (Real.exp (-x))) =
              (Ici (0 : ℝ)).indicator (fun x : ℝ => ENNReal.ofReal (Real.exp (-2 * x))) := by
            funext x
            by_cases hx : 0 ≤ x
            · simp only [gammaPDFReal, hx, ↓reduceIte, Real.Gamma_one, div_one, sub_self,
                Real.rpow_zero, Real.rpow_one, one_mul, mul_one, mem_Ici, Set.indicator_of_mem,
                ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
              congr 2; ring
            · simp [gammaPDFReal, hx]
          rw [hrew, lintegral_indicator measurableSet_Ici,
            Measure.restrict_congr_set Ioi_ae_eq_Ici.symm,
            ← ofReal_integral_eq_lintegral_ofReal
              (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0)
              (ae_of_all _ fun _ => (Real.exp_pos _).le)]
          have hval := integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0
          rw [hval]
          congr 1; norm_num
        simp_rw [h1, Finset.prod_const, Finset.card_range,
          ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      refine hmarkov.trans ?_
      rw [hexp_int, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      have heq : Real.exp (((j : ℝ) + 1) / 2) * (1 / 2 : ℝ) ^ (j + 1) =
          (Real.exp (1 / 2) / 2) ^ (j + 1) := by
        rw [div_pow, div_pow, one_pow, mul_div_assoc', mul_one, ← Real.exp_nat_mul]
        congr 2; push_cast; ring
      exact heq.le
    have hlt1 : Real.exp (1 / 2 : ℝ) / 2 < 1 := by
      rw [div_lt_one (by norm_num : (0 : ℝ) < 2)]
      have h1 : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
        have h := Real.add_one_lt_exp (show (-(1 / 2 : ℝ)) ≠ 0 by norm_num)
        linarith
      rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)] at h1
      linarith
    have hgeom : Summable fun j : ℕ => (Real.exp (1 / 2 : ℝ) / 2) ^ (j + 1) :=
      (summable_geometric_of_lt_one (by positivity) hlt1).comp_injective Nat.succ_injective
    refine ne_top_of_le_ne_top
      (ENNReal.ofReal_ne_top (r := ∑' j : ℕ, (Real.exp (1 / 2) / 2) ^ (j + 1))) ?_
    calc ∑' j, arrivalLaw {e | arrT (j + 1) e ≤ ((j : ℝ) + 1) / 2}
        ≤ ∑' j, ENNReal.ofReal ((Real.exp (1 / 2) / 2) ^ (j + 1)) := tsum_le_tsum hle
      _ = ENNReal.ofReal (∑' j, (Real.exp (1 / 2) / 2) ^ (j + 1)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hgeom).symm
  filter_upwards [ae_eventually_notMem hsum] with e he
  filter_upwards [he] with j hj
  exact lt_of_not_ge hj

private lemma ae_summable_founderPoint {α C : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hC : 0 < C) :
    ∀ᵐ e ∂arrivalLaw, Summable (founderPoint C α e) := by
  filter_upwards [ae_arrivalLaw_pos, ae_arrivalLaw_linear_lower] with e hpos hlin
  have h1 : Summable fun j : ℕ => ((2 * C) ^ (1 / α)) * (((j : ℝ) + 1) ^ (-(1 / α))) := by
    have hgt : 1 < 1 / α := (one_lt_div hα₀).mpr hα₁
    have hs : Summable fun j : ℕ => (((j + 1 : ℕ) : ℝ) ^ (1 / α))⁻¹ :=
      (Real.summable_nat_rpow_inv.mpr hgt).comp_injective Nat.succ_injective
    refine (hs.mul_left ((2 * C) ^ (1 / α))).congr fun j => ?_
    rw [Real.rpow_neg (by positivity), Nat.cast_add, Nat.cast_one]
  refine Summable.of_norm_bounded_eventually_nat h1 ?_
  filter_upwards [hlin] with j hj
  unfold founderPoint
  change ‖(arrT (j + 1) e / C) ^ (-(1 / α))‖ ≤ _
  have hpos_j : 0 < arrT (j + 1) e / C :=
    div_pos (Finset.sum_pos (fun k _ => hpos k) Finset.nonempty_range_add_one) hC
  rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hpos_j _)]
  have hdiv : ((j : ℝ) + 1) / (2 * C) ≤ arrT (j + 1) e / C := by
    rw [div_le_div_iff₀ (by positivity) hC]; nlinarith
  have hle := Real.rpow_le_rpow_of_nonpos (z := -(1 / α)) (by positivity) hdiv
    (neg_nonpos.2 (by positivity))
  refine hle.trans_eq ?_
  rw [Real.div_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity),
    Real.rpow_neg (by positivity), div_inv_eq_mul, mul_comm]

private lemma integrableOn_one_sub_exp_rpow {α C lam : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hC : 0 < C) (hlam : 0 < lam) :
    IntegrableOn (fun s => 1 - Real.exp (-(lam * (s / C) ^ (-(1 / α))))) (Ioi 0) volume := by
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit, integrableOn_union]
  have hm : AEStronglyMeasurable (fun s => 1 - Real.exp (-(lam * (s / C) ^ (-(1 / α))))) :=
    (measurable_const.sub (Real.measurable_exp.comp
      (((measurable_id.div_const C).pow_const _).const_mul lam).neg)).aestronglyMeasurable
  constructor
  · refine Integrable.of_bound hm.restrict 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hnn : 0 ≤ 1 - Real.exp (-(lam * (s / C) ^ (-(1 / α)))) :=
      sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hlam.le
        (Real.rpow_nonneg (div_nonneg hs.1.le hC.le) _))))
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    linarith [Real.exp_pos (-(lam * (s / C) ^ (-(1 / α))))]
  · refine Integrable.mono' (g := fun s => (lam * C ^ (1 / α)) * s ^ (-(1 / α))) ?_
      hm.restrict ?_
    · exact (integrableOn_Ioi_rpow_of_lt (by
        have hgt : 1 < 1 / α := (one_lt_div hα₀).mpr hα₁
        linarith) one_pos).const_mul _
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : 0 < s := zero_lt_one.trans hs
      have hnn : 0 ≤ 1 - Real.exp (-(lam * (s / C) ^ (-(1 / α)))) :=
        sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hlam.le
          (Real.rpow_nonneg (div_nonneg hs0.le hC.le) _))))
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      have h1 : 1 - Real.exp (-(lam * (s / C) ^ (-(1 / α)))) ≤ lam * (s / C) ^ (-(1 / α)) := by
        linarith [Real.add_one_le_exp (-(lam * (s / C) ^ (-(1 / α))))]
      refine h1.trans_eq ?_
      rw [Real.div_rpow hs0.le hC.le, Real.rpow_neg hC.le, div_inv_eq_mul]
      ring

private lemma integral_one_sub_exp_rpow {α C lam : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hC : 0 < C) (hlam : 0 < lam) :
    ∫ s in Ioi (0 : ℝ), (1 - Real.exp (-(lam * (s / C) ^ (-(1 / α))))) =
      C * Real.Gamma (1 - α) * lam ^ α := by
  let φ : ℝ → ℝ := fun u => C * (lam / u) ^ α
  have hderiv : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivWithinAt φ (-(α * C * lam ^ α * u ^ (-α - 1))) (Ioi 0) u := by
    intro u hu
    have hu0 : 0 < u := hu
    have h1 : HasDerivAt (fun x => lam / x) (-lam / u ^ 2) u := by
      have h := (hasDerivAt_const u lam).div (hasDerivAt_id' u) hu0.ne'
      exact h.congr_deriv (by ring)
    have h2 := (h1.rpow_const (p := α) (Or.inl (div_pos hlam hu0).ne')).const_mul C
    refine (h2.congr_deriv ?_).hasDerivWithinAt
    rw [Real.div_rpow hlam.le hu0.le, Real.rpow_sub hlam, Real.rpow_one,
      Real.rpow_sub hu0, Real.rpow_one]
    have hua : u ^ (-α - 1) = (u ^ α * u)⁻¹ := by
      rw [show -α - 1 = -(α + 1) by ring, Real.rpow_neg hu0.le, Real.rpow_add hu0, Real.rpow_one]
    rw [hua]
    have hupos : u ^ α ≠ 0 := (Real.rpow_pos_of_pos hu0 α).ne'
    field_simp [hu0.ne', hlam.ne', hupos]
  have hinj : Set.InjOn φ (Ioi 0) := by
    intro u1 hu1 u2 hu2 h
    have hu1' : 0 < u1 := hu1
    have hu2' : 0 < u2 := hu2
    have h1 : (lam / u1) ^ α = (lam / u2) ^ α := mul_left_cancel₀ hC.ne' h
    have h2 : lam / u1 = lam / u2 := by
      have := congrArg (fun x => x ^ α⁻¹) h1
      rwa [← Real.rpow_mul (div_pos hlam hu1').le, ← Real.rpow_mul (div_pos hlam hu2').le,
        mul_inv_cancel₀ hα₀.ne', Real.rpow_one, Real.rpow_one] at this
    field_simp [hu1'.ne', hu2'.ne', hlam.ne'] at h2
    linarith
  have hrange : φ '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext s
    simp only [mem_image, mem_Ioi, φ]
    constructor
    · rintro ⟨u, hu, rfl⟩; positivity
    · intro hs
      refine ⟨lam * (s / C) ^ (-(1 / α)), by positivity, ?_⟩
      have hdiv : lam / (lam * (s / C) ^ (-(1 / α))) = (s / C) ^ (1 / α) := by
        rw [div_mul_eq_div_div, div_self hlam.ne', one_div, Real.rpow_neg (by positivity), inv_inv]
      rw [hdiv, ← Real.rpow_mul (by positivity), one_div_mul_cancel hα₀.ne', Real.rpow_one,
        mul_div_cancel₀ _ hC.ne']
  have key := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
    (fun s => 1 - Real.exp (-(lam * (s / C) ^ (-(1 / α)))))
  rw [hrange] at key
  rw [key]
  have hpt : ∀ u ∈ Ioi (0 : ℝ),
      |-(α * C * lam ^ α * u ^ (-α - 1))| • (1 - Real.exp (-(lam * (φ u / C) ^ (-(1 / α))))) =
        C * lam ^ α * (α * u ^ (-α - 1) * (1 - Real.exp (-u))) := by
    intro u hu
    have hu0 : 0 < u := hu
    have hpos : 0 < α * C * lam ^ α * u ^ (-α - 1) := by positivity
    rw [abs_neg, abs_of_pos hpos, smul_eq_mul]
    have hφ : lam * (φ u / C) ^ (-(1 / α)) = u := by
      dsimp only [φ]
      rw [mul_div_cancel_left₀ _ hC.ne', ← Real.rpow_mul (div_pos hlam hu0).le,
        mul_neg, mul_one_div_cancel hα₀.ne', Real.rpow_neg_one, inv_div,
        mul_div_cancel₀ _ hlam.ne']
    rw [hφ]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul]
  have hibp : ∫ u in Ioi (0 : ℝ), α * u ^ (-α - 1) * (1 - Real.exp (-u)) =
      Real.Gamma (1 - α) := by
    have hgam : Real.Gamma (1 - α) = ∫ u in Ioi (0 : ℝ), u ^ (-α) * Real.exp (-u) := by
      rw [Real.Gamma_eq_integral (by linarith)]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      rw [show (1 - α) - 1 = -α by ring, mul_comm]
    rw [hgam]
    have hF : ∀ a b : ℝ, 0 < a → a ≤ b →
        ∫ u in a..b, (α * u ^ (-α - 1) * (1 - Real.exp (-u)) - u ^ (-α) * Real.exp (-u)) =
          (-(b ^ (-α) * (1 - Real.exp (-b)))) - (-(a ^ (-α) * (1 - Real.exp (-a)))) := by
      intro a b ha hab
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u => -(u ^ (-α) * (1 - Real.exp (-u)))) (fun u hu => ?_) ?_
      · rw [uIcc_of_le hab] at hu
        have hu0 : 0 < u := ha.trans_le hu.1
        have h1 := (hasDerivAt_rpow_const (p := -α) (Or.inl hu0.ne')).mul
          ((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_id' u).neg.exp))
        exact h1.neg.congr_deriv (by
          simp only [Pi.sub_apply, Pi.neg_apply]
          rw [show -α - 1 = -1 - α by ring]; ring)
      · refine ContinuousOn.intervalIntegrable ?_
        refine ContinuousOn.sub ?_ ?_
        · refine (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
            fun u hu => Or.inl (ha.trans_le (uIcc_of_le hab ▸ hu).1).ne')).mul (by fun_prop)
        · exact (ContinuousOn.rpow_const continuousOn_id
            fun u hu => Or.inl (ha.trans_le (uIcc_of_le hab ▸ hu).1).ne').mul (by fun_prop)
    have hint1 : IntegrableOn (fun u => α * u ^ (-α - 1) * (1 - Real.exp (-u))) (Ioi 0) volume := by
      have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
      rw [hsplit, integrableOn_union]
      constructor
      · refine Integrable.mono' (g := fun u => α * u ^ (-α)) ?_ ?_ ?_
        · exact (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -α)).1.const_mul α
        · exact ((measurable_const.mul (measurable_id.pow_const _)).mul
            (measurable_const.sub (Real.measurable_exp.comp measurable_neg))).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          have hu0 : 0 < u := hu.1
          have h1 : 1 - Real.exp (-u) ≤ u := by linarith [Real.add_one_le_exp (-u)]
          have h2 : 0 ≤ 1 - Real.exp (-u) := sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          calc α * u ^ (-α - 1) * (1 - Real.exp (-u))
              ≤ α * u ^ (-α - 1) * u := by gcongr
            _ = α * u ^ (-α) := by
                rw [mul_assoc, ← Real.rpow_add_one hu0.ne']; congr 2; ring
      · refine Integrable.mono' (g := fun u => α * u ^ (-α - 1)) ?_ ?_ ?_
        · exact (integrableOn_Ioi_rpow_of_lt (by linarith : -α - 1 < -1) one_pos).const_mul α
        · exact ((measurable_const.mul (measurable_id.pow_const _)).mul
            (measurable_const.sub (Real.measurable_exp.comp measurable_neg))).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          have hu0 : 0 < u := zero_lt_one.trans hu
          have h2 : 0 ≤ 1 - Real.exp (-u) := sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
          have h3 : 1 - Real.exp (-u) ≤ 1 := by linarith [Real.exp_pos (-u)]
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          calc α * u ^ (-α - 1) * (1 - Real.exp (-u))
              ≤ α * u ^ (-α - 1) * 1 := by gcongr
            _ = α * u ^ (-α - 1) := mul_one _
    have hint2 : IntegrableOn (fun u => u ^ (-α) * Real.exp (-u)) (Ioi 0) volume := by
      have h := Real.GammaIntegral_convergent (show 0 < 1 - α by linarith)
      exact h.congr_fun (fun u _ => by rw [show (1 - α) - 1 = -α by ring, mul_comm])
        measurableSet_Ioi
    have hdiff_int : IntegrableOn
        (fun u => α * u ^ (-α - 1) * (1 - Real.exp (-u)) - u ^ (-α) * Real.exp (-u))
        (Ioi 0) volume := hint1.sub hint2
    have hlim_int : Tendsto (fun n : ℕ => ∫ u in (1 / ((n : ℝ) + 1))..((n : ℝ) + 1),
        (α * u ^ (-α - 1) * (1 - Real.exp (-u)) - u ^ (-α) * Real.exp (-u)))
        atTop (𝓝 (∫ u in Ioi (0 : ℝ),
          (α * u ^ (-α - 1) * (1 - Real.exp (-u)) - u ^ (-α) * Real.exp (-u)))) := by
      have ha : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          tendsto_one_div_add_atTop_nhds_zero_nat
          (Eventually.of_forall fun n => div_pos one_pos (by positivity))
      have hb : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have hsplit_n : ∀ n : ℕ, ∫ u in (1 / ((n : ℝ) + 1))..((n : ℝ) + 1),
          (α * u ^ (-α - 1) * (1 - Real.exp (-u)) - u ^ (-α) * Real.exp (-u)) =
          (∫ u in (1 / ((n : ℝ) + 1))..(1 : ℝ),
            (α * u ^ (-α - 1) * (1 - Real.exp (-u)) - u ^ (-α) * Real.exp (-u))) +
          (∫ u in (1 : ℝ)..((n : ℝ) + 1),
            (α * u ^ (-α - 1) * (1 - Real.exp (-u)) - u ^ (-α) * Real.exp (-u))) := fun n => by
        symm
        refine intervalIntegral.integral_add_adjacent_intervals ?_ ?_
        · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le
            (by rw [div_le_one (by positivity)]; linarith)]
          exact hdiff_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (by positivity)))
        · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
          exact hdiff_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi zero_le_one))
      simp_rw [hsplit_n]
      have hleft : Tendsto (fun n : ℕ => ∫ u in (1 / ((n : ℝ) + 1))..(1 : ℝ),
          (α * u ^ (-α - 1) * (1 - Real.exp (-u)) - u ^ (-α) * Real.exp (-u))) atTop
          (𝓝 (∫ u in Ioc (0 : ℝ) 1,
            (α * u ^ (-α - 1) * (1 - Real.exp (-u)) - u ^ (-α) * Real.exp (-u)))) := by
        have hrew : ∀ n : ℕ, ∫ u in (1 / ((n : ℝ) + 1))..(1 : ℝ),
            (α * u ^ (-α - 1) * (1 - Real.exp (-u)) - u ^ (-α) * Real.exp (-u)) =
            ∫ u in Ioc (0 : ℝ) 1, (Ioc (1 / ((n : ℝ) + 1)) 1).indicator
              (fun u => α * u ^ (-α - 1) * (1 - Real.exp (-u)) - u ^ (-α) * Real.exp (-u)) u := by
          intro n
          rw [intervalIntegral.integral_of_le (by rw [div_le_one (by positivity)]; linarith),
            setIntegral_indicator measurableSet_Ioc,
            inter_eq_right.mpr (Ioc_subset_Ioc_left (by positivity))]
        simp_rw [hrew]
        refine tendsto_integral_of_dominated_convergence
          (fun u => ‖α * u ^ (-α - 1) * (1 - Real.exp (-u)) - u ^ (-α) * Real.exp (-u)‖) ?_
          (hdiff_int.mono_set Ioc_subset_Ioi_self).norm ?_ ?_
        · intro n
          exact (hdiff_int.mono_set Ioc_subset_Ioi_self).aestronglyMeasurable.indicator
            measurableSet_Ioc
        · intro n
          exact ae_of_all _ fun u => norm_indicator_le_norm_self _ u
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          have hev : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / ((n : ℝ) + 1) < u :=
            tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hu.1)
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hev] with n hn
          rw [Set.indicator_of_mem (show u ∈ Ioc (1 / ((n : ℝ) + 1)) 1 from ⟨hn, hu.2⟩)]
      have hright := intervalIntegral_tendsto_integral_Ioi (a := (1 : ℝ))
        (hdiff_int.mono_set (Ioi_subset_Ioi zero_le_one)) hb
      have hunion : (∫ u in Ioc (0 : ℝ) 1,
          (α * u ^ (-α - 1) * (1 - Real.exp (-u)) - u ^ (-α) * Real.exp (-u))) +
        (∫ u in Ioi (1 : ℝ),
          (α * u ^ (-α - 1) * (1 - Real.exp (-u)) - u ^ (-α) * Real.exp (-u))) =
        ∫ u in Ioi (0 : ℝ),
          (α * u ^ (-α - 1) * (1 - Real.exp (-u)) - u ^ (-α) * Real.exp (-u)) := by
        rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hdiff_int.mono_set Ioc_subset_Ioi_self)
          (hdiff_int.mono_set (Ioi_subset_Ioi zero_le_one)), Ioc_union_Ioi_eq_Ioi zero_le_one]
      rw [← hunion]
      exact hleft.add hright
    have hlim_zero : Tendsto (fun n : ℕ => ∫ u in (1 / ((n : ℝ) + 1))..((n : ℝ) + 1),
        (α * u ^ (-α - 1) * (1 - Real.exp (-u)) - u ^ (-α) * Real.exp (-u)))
        atTop (𝓝 0) := by
      have heq : ∀ n : ℕ, ∫ u in (1 / ((n : ℝ) + 1))..((n : ℝ) + 1),
          (α * u ^ (-α - 1) * (1 - Real.exp (-u)) - u ^ (-α) * Real.exp (-u)) =
          (-(((n : ℝ) + 1) ^ (-α) * (1 - Real.exp (-((n : ℝ) + 1))))) -
            (-((1 / ((n : ℝ) + 1)) ^ (-α) * (1 - Real.exp (-(1 / ((n : ℝ) + 1)))))) := fun n =>
        hF _ _ (by positivity) (by rw [div_le_iff₀ (by positivity)]; nlinarith)
      simp_rw [heq]
      have hB : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (-α) * (1 - Real.exp (-((n : ℝ) + 1))))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (-α)) atTop (𝓝 0) :=
          (tendsto_rpow_neg_atTop hα₀).comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h2 : Tendsto (fun n : ℕ => 1 - Real.exp (-((n : ℝ) + 1))) atTop (𝓝 1) := by
          have hadd : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
            tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
          have hexp : Tendsto (fun n : ℕ => Real.exp (-((n : ℝ) + 1))) atTop (𝓝 0) :=
            Real.tendsto_exp_neg_atTop_nhds_zero.comp hadd
          simpa using tendsto_const_nhds.sub hexp
        simpa using h1.mul h2
      have hA : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) ^ (-α) *
          (1 - Real.exp (-(1 / ((n : ℝ) + 1))))) atTop (𝓝 0) := by
        have hdom_lim : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (α - 1)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun x : ℝ => x ^ (-(1 - α))) atTop (𝓝 0) :=
            tendsto_rpow_neg_atTop (show 0 < 1 - α by linarith)
          have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (-(1 - α))) atTop (𝓝 0) :=
            h1.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          exact h2.congr fun n => by congr 1; ring
        refine squeeze_zero (fun n => by
          have hnn : 0 ≤ 1 - Real.exp (-(1 / ((n : ℝ) + 1))) :=
            sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
          positivity) (fun n => ?_) hdom_lim
        have h1 : 1 - Real.exp (-(1 / ((n : ℝ) + 1))) ≤ 1 / ((n : ℝ) + 1) := by
          linarith [Real.add_one_le_exp (-(1 / ((n : ℝ) + 1)))]
        calc (1 / ((n : ℝ) + 1)) ^ (-α) * (1 - Real.exp (-(1 / ((n : ℝ) + 1))))
            ≤ (1 / ((n : ℝ) + 1)) ^ (-α) * (1 / ((n : ℝ) + 1)) := by gcongr
          _ = ((n : ℝ) + 1) ^ (α - 1) := by
              rw [one_div, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
                ← Real.rpow_neg_one, ← Real.rpow_add (by positivity), sub_eq_add_neg]
      simpa using hB.neg.sub hA.neg
    have h0 := tendsto_nhds_unique hlim_int hlim_zero
    rw [integral_sub hint1 hint2] at h0
    linarith
  rw [hibp]; ring

private lemma measurable_prod_arrCount (T : ℝ≥0) {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable fun e : ℕ → ℝ => ∏ j : Fin (arrCount T e), g (arrT (j + 1) e) := by
  have h1 : (fun e : ℕ → ℝ => ∏ j : Fin (arrCount T e), g (arrT (j + 1) e)) =
      (fun p : ℕ × (ℕ → ℝ) => ∏ j ∈ Finset.range p.1, g (arrT (j + 1) p.2)) ∘
        (fun e => (arrCount T e, e)) := by
    funext e
    dsimp only [Function.comp_apply]
    exact Fin.prod_univ_eq_prod_range (fun j => g (arrT (j + 1) e)) (arrCount T e)
  rw [h1]
  refine (measurable_from_prod_countable_right fun n => ?_).comp
    ((measurable_arrCount T).prodMk measurable_id)
  exact Finset.measurable_prod (Finset.range n) fun j _ => hg.comp (measurable_arrT (j + 1))

private lemma integral_exp_neg_founderSum {α C lam : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hC : 0 < C) (hlam : 0 ≤ lam) :
    ∫ e, Real.exp (-(lam * founderSum C α e)) ∂arrivalLaw =
      Real.exp (-(C * Real.Gamma (1 - α) * lam ^ α)) := by
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · simp [Real.zero_rpow hα₀.ne']
  have htrunc : ∀ ε : ℝ, 0 < ε →
      ∫ e, Real.exp (-(lam * ∑' j, (max (arrT (j + 1) e) ε / C) ^ (-(1 / α)))) ∂arrivalLaw =
        Real.exp (-∫ s in Ioi (0 : ℝ),
          (1 - Real.exp (-(lam * (max s ε / C) ^ (-(1 / α)))))) := by
    intro ε hε
    let g : ℝ → ℝ := fun s => Real.exp (-(lam * (max s ε / C) ^ (-(1 / α))))
    have hg_cont : Continuous g := by
      refine Real.continuous_exp.comp (Continuous.neg (continuous_const.mul ?_))
      exact Continuous.rpow_const ((continuous_id.max continuous_const).div_const C)
        fun s => Or.inl (div_pos (lt_of_lt_of_le hε (le_max_right s ε)) hC).ne'
    have hg_nonneg : ∀ s, 0 ≤ g s := fun s => (Real.exp_pos _).le
    have hg_le_one : ∀ s, g s ≤ 1 := fun s =>
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hlam_pos.le
        (Real.rpow_nonneg (div_nonneg (le_trans hε.le (le_max_right s ε)) hC.le) _)))
    have hN : ∀ N : ℕ,
        ∫ e, (∏ j : Fin (arrCount (N : ℝ≥0) e), g (arrT (j + 1) e)) ∂arrivalLaw =
          Real.exp (-∫ s in (0 : ℝ)..(N : ℝ), (1 - g s)) := by
      intro N
      have hlin := lintegral_prod_arrivalTime_exp (N : ℝ≥0) hg_cont hg_nonneg
      have hprod_eq : ∀ e : ℕ → ℝ,
          ENNReal.ofReal (∏ j : Fin (arrCount (N : ℝ≥0) e), g (arrT (j + 1) e)) =
            ∏ j : Fin (arrCount (N : ℝ≥0) e), ENNReal.ofReal (g (arrT (j + 1) e)) := fun e =>
        ENNReal.ofReal_prod_of_nonneg fun j _ => hg_nonneg _
      have hint_g : Integrable (fun e => ∏ j : Fin (arrCount (N : ℝ≥0) e), g (arrT (j + 1) e))
          arrivalLaw := by
        refine Integrable.of_bound
          (measurable_prod_arrCount (N : ℝ≥0) hg_cont.measurable).aestronglyMeasurable 1
          (ae_of_all _ fun e => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun j _ => hg_nonneg _)]
        exact Finset.prod_le_one₀ (fun j _ => hg_nonneg _) (fun j _ => hg_le_one _)
      have h1 : ENNReal.ofReal (∫ e, (∏ j : Fin (arrCount (N : ℝ≥0) e), g (arrT (j + 1) e))
            ∂arrivalLaw) =
          ENNReal.ofReal (Real.exp (-((N : ℝ) - ∫ s in (0 : ℝ)..(N : ℝ), g s))) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_g
          (ae_of_all _ fun e => Finset.prod_nonneg fun j _ => hg_nonneg _)]
        simp_rw [hprod_eq]
        exact hlin
      have h2 := (ENNReal.ofReal_eq_ofReal_iff
        (integral_nonneg fun e => Finset.prod_nonneg fun j _ => hg_nonneg _)
        (Real.exp_pos _).le).mp h1
      rw [h2]
      congr 1
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hg_cont.intervalIntegrable 0 N),
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    have hlim_lhs : Tendsto (fun N : ℕ =>
        ∫ e, (∏ j : Fin (arrCount (N : ℝ≥0) e), g (arrT (j + 1) e)) ∂arrivalLaw) atTop
        (𝓝 (∫ e, Real.exp (-(lam * ∑' j, (max (arrT (j + 1) e) ε / C) ^ (-(1 / α))))
          ∂arrivalLaw)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_
        (integrable_const 1) ?_ ?_
      · intro N
        exact (measurable_prod_arrCount (N : ℝ≥0) hg_cont.measurable).aestronglyMeasurable
      · intro N
        refine ae_of_all _ fun e => ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun j _ => hg_nonneg _)]
        exact Finset.prod_le_one₀ (fun j _ => hg_nonneg _) (fun j _ => hg_le_one _)
      · filter_upwards [ae_arrivalLaw_pos, ae_arrivalLaw_linear_lower,
          ae_summable_founderPoint hα₀ hα₁ hC] with e hpos hlin hsum
        have hsum_max : Summable fun j => (max (arrT (j + 1) e) ε / C) ^ (-(1 / α)) := by
          refine Summable.of_nonneg_of_le (fun j => Real.rpow_nonneg
            (div_nonneg (le_trans hε.le (le_max_right _ _)) hC.le) _) (fun j => ?_) hsum
          exact Real.rpow_le_rpow_of_nonpos (div_pos (Finset.sum_pos (fun k _ => hpos k)
            Finset.nonempty_range_add_one) hC)
            (div_le_div_of_nonneg_right (le_max_left _ _) hC.le) (neg_nonpos.2 (by positivity))
        have hcnt_top : Tendsto (fun N : ℕ => arrCount (N : ℝ≥0) e) atTop atTop := by
          rw [tendsto_atTop_atTop]
          intro M
          obtain ⟨N, hN⟩ := exists_nat_gt (arrT M e)
          refine ⟨N, fun n hn => ?_⟩
          have hfin : {k : ℕ | arrT (k + 1) e ≤ (n : ℝ)}.Finite := by
            rw [Filter.eventually_atTop] at hlin
            obtain ⟨K, hK⟩ := hlin
            refine (Set.finite_Iio (max K (2 * n))).subset fun k hk => ?_
            by_contra hge
            simp only [mem_Iio, not_lt, max_le_iff] at hge
            have h1 := hK k hge.1
            have h2 : (n : ℝ) < ((k : ℝ) + 1) / 2 := by
              have : (2 * n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge.2
              linarith
            linarith [mem_ofPred_eq.mp hk]
          have hsub : (Finset.range M : Set ℕ) ⊆ {k : ℕ | arrT (k + 1) e ≤ (n : ℝ)} := by
            intro k hk
            rw [Finset.mem_coe, Finset.mem_range] at hk
            have hmono : arrT (k + 1) e ≤ arrT M e :=
              PoissonProcess.arrivalTime_mono _ e (fun i => (hpos i).le) hk
            exact hmono.trans (hN.le.trans (Nat.cast_le.mpr hn))
          calc M = (Finset.range M).card := (Finset.card_range M).symm
            _ = (Finset.range M : Set ℕ).ncard := (Set.ncard_coe_finset _).symm
            _ ≤ {k : ℕ | arrT (k + 1) e ≤ (n : ℝ)}.ncard := Set.ncard_le_ncard hsub hfin
            _ = arrCount (n : ℝ≥0) e := rfl
        have hprod_exp : ∀ N : ℕ, ∏ j : Fin (arrCount (N : ℝ≥0) e), g (arrT (j + 1) e) =
            Real.exp (-(lam * ∑ j ∈ Finset.range (arrCount (N : ℝ≥0) e),
              (max (arrT (j + 1) e) ε / C) ^ (-(1 / α)))) := fun N => by
          rw [Fin.prod_univ_eq_prod_range (fun j => g (arrT (j + 1) e)),
            ← Real.exp_sum]
          congr 1
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        simp_rw [hprod_exp]
        exact (Real.continuous_exp.tendsto _).comp
          (((hsum_max.hasSum.tendsto_sum_nat.comp hcnt_top).const_mul lam).neg)
    have hlim_rhs : Tendsto (fun N : ℕ => Real.exp (-∫ s in (0 : ℝ)..(N : ℝ), (1 - g s))) atTop
        (𝓝 (Real.exp (-∫ s in Ioi (0 : ℝ), (1 - g s)))) := by
      have hint_g : IntegrableOn (fun s => 1 - g s) (Ioi 0) volume := by
        refine Integrable.mono' (integrableOn_one_sub_exp_rpow hα₀ hα₁ hC hlam_pos)
          (continuous_const.sub hg_cont).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (hg_le_one s))]
        have hrpow : (max s ε / C) ^ (-(1 / α)) ≤ (s / C) ^ (-(1 / α)) :=
          Real.rpow_le_rpow_of_nonpos (div_pos hs hC)
            (div_le_div_of_nonneg_right (le_max_left s ε) hC.le) (neg_nonpos.2 (by positivity))
        have hexp : Real.exp (-(lam * (s / C) ^ (-(1 / α)))) ≤ g s :=
          Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hrpow hlam_pos.le))
        linarith
      exact (Real.continuous_exp.tendsto _).comp
        ((intervalIntegral_tendsto_integral_Ioi 0 hint_g tendsto_natCast_atTop_atTop).neg)
    have h1 : (fun N : ℕ => ∫ e, (∏ j : Fin (arrCount (N : ℝ≥0) e), g (arrT (j + 1) e))
        ∂arrivalLaw) = fun N : ℕ => Real.exp (-∫ s in (0 : ℝ)..(N : ℝ), (1 - g s)) :=
      funext hN
    rw [h1] at hlim_lhs
    exact tendsto_nhds_unique hlim_lhs hlim_rhs
  -- Step 2: Send ε_n = 1 / (n + 1) → 0⁺ by dominated convergence
  let eps : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have heps_pos : ∀ n, 0 < eps n := fun n => by positivity
  have hlim_L : Tendsto (fun n : ℕ =>
      ∫ e, Real.exp (-(lam * ∑' j, (max (arrT (j + 1) e) (eps n) / C) ^ (-(1 / α)))) ∂arrivalLaw)
      atTop (𝓝 (∫ e, Real.exp (-(lam * founderSum C α e)) ∂arrivalLaw)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_
      (integrable_const 1) ?_ ?_
    · intro n
      refine (Real.measurable_exp.comp (Measurable.neg (measurable_const.mul ?_))
        ).aestronglyMeasurable
      exact Measurable.tsum fun j =>
        (((measurable_arrT (j + 1)).max measurable_const).div_const C).pow_const _
    · intro n
      refine ae_of_all _ fun e => ?_
      have hnn : 0 ≤ ∑' j, (max (arrT (j + 1) e) (eps n) / C) ^ (-(1 / α)) :=
        tsum_nonneg fun j => Real.rpow_nonneg
          (div_nonneg (le_trans (heps_pos n).le (le_max_right _ _)) hC.le) _
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hlam_pos.le hnn))
    · filter_upwards [ae_arrivalLaw_pos] with e hpos
      have h1 : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have hev : ∀ᶠ n : ℕ in atTop, eps n < arrT 1 e :=
        h1.eventually (gt_mem_nhds (by simpa [arrT, PoissonProcess.arrivalTime] using hpos 0))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with n hn
      congr 3
      refine tsum_congr fun j => ?_
      have hle : eps n ≤ arrT (j + 1) e :=
        hn.le.trans (PoissonProcess.arrivalTime_mono _ e (fun i => (hpos i).le)
          (Nat.succ_le_succ (Nat.zero_le j)))
      rw [max_eq_left hle]; rfl
  have hlim_R : Tendsto (fun n : ℕ =>
      Real.exp (-∫ s in Ioi (0 : ℝ), (1 - Real.exp (-(lam * (max s (eps n) / C) ^ (-(1 / α)))))))
      atTop (𝓝 (Real.exp (-∫ s in Ioi (0 : ℝ),
        (1 - Real.exp (-(lam * (s / C) ^ (-(1 / α)))))))) := by
    refine (Real.continuous_exp.tendsto _).comp (Tendsto.neg ?_)
    refine tendsto_integral_of_dominated_convergence
      (fun s => 1 - Real.exp (-(lam * (s / C) ^ (-(1 / α))))) ?_
      (integrableOn_one_sub_exp_rpow hα₀ hα₁ hC hlam_pos) ?_ ?_
    · intro n
      exact (measurable_const.sub (Real.measurable_exp.comp
        ((((measurable_id.max measurable_const).div_const C).pow_const _).const_mul lam).neg)
        ).aestronglyMeasurable
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hnn : 0 ≤ 1 - Real.exp (-(lam * (max s (eps n) / C) ^ (-(1 / α)))) :=
        sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hlam_pos.le
          (Real.rpow_nonneg (div_nonneg (le_trans (heps_pos n).le (le_max_right _ _)) hC.le) _))))
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      have hrpow : (max s (eps n) / C) ^ (-(1 / α)) ≤ (s / C) ^ (-(1 / α)) :=
        Real.rpow_le_rpow_of_nonpos (div_pos hs hC)
          (div_le_div_of_nonneg_right (le_max_left s _) hC.le) (neg_nonpos.2 (by positivity))
      have hexp : Real.exp (-(lam * (s / C) ^ (-(1 / α)))) ≤
          Real.exp (-(lam * (max s (eps n) / C) ^ (-(1 / α)))) :=
        Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hrpow hlam_pos.le))
      linarith
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have h1 : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have hev : ∀ᶠ n : ℕ in atTop, eps n < s := h1.eventually (gt_mem_nhds hs)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with n hn
      rw [max_eq_left hn.le]
  have heq : (fun n : ℕ =>
      ∫ e, Real.exp (-(lam * ∑' j, (max (arrT (j + 1) e) (eps n) / C) ^ (-(1 / α)))) ∂arrivalLaw) =
      fun n : ℕ => Real.exp (-∫ s in Ioi (0 : ℝ),
        (1 - Real.exp (-(lam * (max s (eps n) / C) ^ (-(1 / α)))))) :=
    funext fun n => htrunc (eps n) (heps_pos n)
  rw [heq] at hlim_L
  rw [tendsto_nhds_unique hlim_L hlim_R, integral_one_sub_exp_rpow hα₀ hα₁ hC hlam_pos]

/-! ### Section 3: Expected founder count `lintegral_founderCount` -/

private lemma measurable_founderPoint (C α : ℝ) (j : ℕ) :
    Measurable fun e : ℕ → ℝ => founderPoint C α e j := by
  unfold founderPoint
  exact ((measurable_arrT (j + 1)).div_const C).pow_const _

private lemma measurable_founderSum (C α : ℝ) :
    Measurable fun e : ℕ → ℝ => founderSum C α e := by
  unfold founderSum
  exact Measurable.tsum fun j => measurable_founderPoint C α j

private lemma arrivalLaw_split_head_mid_tail (j : ℕ) :
    arrivalLaw.map (fun e : ℕ → ℝ =>
        ((fun r : Fin j => e r.1), (e j, fun k : ℕ => e (j + 1 + k)))) =
      (Measure.pi fun _ : Fin j => expMeasure (1 : ℝ)).prod
        ((expMeasure (1 : ℝ)).prod arrivalLaw) := by
  have := isProbabilityMeasure_expMeasure (one_pos : (0 : ℝ) < 1)
  let e_idx : Fin j ⊕ (Unit ⊕ ℕ) ≃ ℕ :=
    { toFun := fun s => match s with
        | Sum.inl r => r.1
        | Sum.inr (Sum.inl ()) => j
        | Sum.inr (Sum.inr k) => j + 1 + k
      invFun := fun n =>
        if h : n < j then Sum.inl ⟨n, h⟩
        else if n = j then Sum.inr (Sum.inl ())
        else Sum.inr (Sum.inr (n - (j + 1)))
      left_inv := fun s => by
        rcases s with ⟨r, hr⟩ | ⟨⟩ | k
        · simp [hr]
        · simp
        · have h1 : ¬ (j + 1 + k < j) := by omega
          have h2 : j + 1 + k ≠ j := by omega
          simp [h1, h2]
      right_inv := fun n => by
        by_cases h1 : n < j
        · simp [h1]
        · by_cases h2 : n = j
          · simp [h2]
          · simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
            omega }
  have h1 : arrivalLaw.map (fun e s => e (e_idx s)) =
      Measure.infinitePi (fun _ : Fin j ⊕ (Unit ⊕ ℕ) => expMeasure (1 : ℝ)) := by
    unfold arrivalLaw
    exact Measure.map_infinitePi_infinitePi_of_inj e_idx.injective
  have h2 := infinitePi_sum_prod (α := Fin j) (β := Unit ⊕ ℕ) (expMeasure (1 : ℝ))
  have h3 := infinitePi_sum_prod (α := Unit) (β := ℕ) (expMeasure (1 : ℝ))
  have hunit : (Measure.infinitePi (fun _ : Unit => expMeasure (1 : ℝ))).map (fun f => f ()) =
      expMeasure (1 : ℝ) := Measure.infinitePi_map_eval _ ()
  have hcomp : (fun e : ℕ → ℝ => ((fun r : Fin j => e r.1), (e j, fun k : ℕ => e (j + 1 + k)))) =
      (Prod.map id (Prod.map (fun f : Unit → ℝ => f ()) id ∘
        fun g : Unit ⊕ ℕ → ℝ => (fun u => g (.inl u), fun k => g (.inr k)))) ∘
      (fun h : Fin j ⊕ (Unit ⊕ ℕ) → ℝ => (fun r => h (.inl r), fun v => h (.inr v))) ∘
      (fun e s => e (e_idx s)) := by
    funext e; rfl
  have hm1 : Measurable (fun e : ℕ → ℝ => fun s => e (e_idx s)) :=
    Measurable.of_eval fun s => measurable_pi_apply (e_idx s)
  have hm2 : Measurable (fun h : Fin j ⊕ (Unit ⊕ ℕ) → ℝ =>
      (fun r => h (Sum.inl r), fun v => h (Sum.inr v))) :=
    (Measurable.of_eval fun r => measurable_pi_apply (Sum.inl r)).prodMk
      (Measurable.of_eval fun v => measurable_pi_apply (Sum.inr v))
  have hm3a : Measurable (fun g : Unit ⊕ ℕ → ℝ =>
      (fun u => g (Sum.inl u), fun k => g (Sum.inr k))) :=
    (Measurable.of_eval fun u => measurable_pi_apply (Sum.inl u)).prodMk
      (Measurable.of_eval fun k => measurable_pi_apply (Sum.inr k))
  have hm3b : Measurable (Prod.map (fun f : Unit → ℝ => f ()) (id : (ℕ → ℝ) → ℕ → ℝ)) :=
    (measurable_pi_apply ()).prodMap measurable_id
  have hm3 : Measurable (Prod.map (id : (Fin j → ℝ) → Fin j → ℝ)
      (Prod.map (fun f : Unit → ℝ => f ()) id ∘
        fun g : Unit ⊕ ℕ → ℝ => (fun u => g (.inl u), fun k => g (.inr k)))) :=
    measurable_id.prodMap (hm3b.comp hm3a)
  rw [hcomp, ← Measure.map_map hm3 (hm2.comp hm1), ← Measure.map_map hm2 hm1, h1, h2,
    ← Measure.map_prod_map _ _ measurable_id (hm3b.comp hm3a), Measure.map_id,
    Measure.infinitePi_eq_pi, ← Measure.map_map hm3b hm3a, h3,
    ← Measure.map_prod_map _ _ (measurable_pi_apply ()) measurable_id, hunit, Measure.map_id]
  rfl

private lemma arrivalLaw_cons :
    ((expMeasure (1 : ℝ)).prod arrivalLaw).map
        (fun p : ℝ × (ℕ → ℝ) => fun k : ℕ => Nat.casesOn (motive := fun _ => ℝ) k p.1 p.2) =
      arrivalLaw := by
  have := isProbabilityMeasure_expMeasure (one_pos : (0 : ℝ) < 1)
  have h0 := arrivalLaw_split_head_mid_tail 0
  have h1 : ((Measure.pi fun _ : Fin 0 => expMeasure (1 : ℝ)).prod
      ((expMeasure (1 : ℝ)).prod arrivalLaw)).map Prod.snd =
      (expMeasure (1 : ℝ)).prod arrivalLaw := by
    simp [Measure.map_snd_prod]
  have hinv : (fun p : ℝ × (ℕ → ℝ) => fun k : ℕ => Nat.casesOn (motive := fun _ => ℝ) k p.1 p.2) ∘
      (fun e : ℕ → ℝ => (e 0, fun k : ℕ => e (k + 1))) = id := by
    funext e k; cases k <;> simp
  have hm_cons : Measurable
      (fun p : ℝ × (ℕ → ℝ) => fun k : ℕ => Nat.casesOn (motive := fun _ => ℝ) k p.1 p.2) :=
    Measurable.of_eval fun k => by
      cases k with
      | zero => exact measurable_fst
      | succ n => exact (measurable_pi_apply n).comp measurable_snd
  have hm_split : Measurable (fun e : ℕ → ℝ => (e 0, fun k : ℕ => e (k + 1))) :=
    (measurable_pi_apply 0).prodMk (Measurable.of_eval fun k => measurable_pi_apply (k + 1))
  have hmap : arrivalLaw.map (fun e : ℕ → ℝ => (e 0, fun k : ℕ => e (k + 1))) =
      (expMeasure (1 : ℝ)).prod arrivalLaw := by
    have hm0 : Measurable (fun e : ℕ → ℝ =>
        ((fun r : Fin 0 => e r.1), (e 0, fun k : ℕ => e (0 + 1 + k)))) :=
      (Measurable.of_eval fun r : Fin 0 => measurable_pi_apply r.1).prodMk
        ((measurable_pi_apply 0).prodMk
          (Measurable.of_eval fun k => measurable_pi_apply (0 + 1 + k)))
    have hcomp_eq : Prod.snd ∘ (fun e : ℕ → ℝ =>
        ((fun r : Fin 0 => e r.1), (e 0, fun k : ℕ => e (0 + 1 + k)))) =
        (fun e : ℕ → ℝ => (e 0, fun k : ℕ => e (k + 1))) := by
      funext e; simp [add_comm]
    rw [← h1, ← h0, Measure.map_map measurable_snd hm0, hcomp_eq]
  rw [← hmap, Measure.map_map hm_cons hm_split, hinv, Measure.map_id]

private lemma lintegral_expMeasure_one {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ t, f t ∂(expMeasure (1 : ℝ)) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) * f t := by
  unfold expMeasure gammaMeasure gammaPDF
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf]
  rw [Measure.restrict_congr_set Ioi_ae_eq_Ici, ← lintegral_indicator measurableSet_Ici]
  congr 1; funext t
  by_cases ht : 0 ≤ t
  · simp [gammaPDFReal, ht, Real.Gamma_one]
  · simp [gammaPDFReal, ht]

private noncomputable def meckeHeadS (α : ℝ) (j : ℕ) (x : Fin j → ℝ) : ℝ :=
  ∑ r : Fin j,
    (∑ m ∈ (Finset.range (r.1 + 1)).attach,
      x ⟨m.1, lt_of_lt_of_le (Finset.mem_range.mp m.2) r.2⟩) ^ (-(1 / α))

private noncomputable def meckeTailS (α : ℝ) (y : ℝ) (e' : ℕ → ℝ) : ℝ :=
  ∑' m : ℕ, (y + arrT (m + 1) e') ^ (-(1 / α))

private noncomputable def meckeP (α c : ℝ) (j : ℕ) (x : Fin j → ℝ) (y : ℝ) : ℝ≥0∞ :=
  arrivalLaw {e' | meckeHeadS α j x + meckeTailS α y e' ≤ c * y ^ (-(1 / α))}

private lemma measurable_meckeHeadS (α : ℝ) (j : ℕ) : Measurable (meckeHeadS α j) :=
  Finset.measurable_sum _ fun r _ =>
    (Finset.measurable_sum _ fun m _ =>
      measurable_pi_apply
        (⟨m.1, lt_of_lt_of_le (Finset.mem_range.mp m.2) r.2⟩ : Fin j)).pow_const _

private lemma measurable_meckeTailS (α : ℝ) : Measurable (Function.uncurry (meckeTailS α)) :=
  Measurable.tsum fun m =>
    (measurable_fst.add ((measurable_arrT (m + 1)).comp measurable_snd)).pow_const _

private lemma measurable_meckeP (α c : ℝ) (j : ℕ) :
    Measurable (Function.uncurry (meckeP α c j)) := by
  have hset : MeasurableSet {q : ((Fin j → ℝ) × ℝ) × (ℕ → ℝ) |
      meckeHeadS α j q.1.1 + meckeTailS α q.1.2 q.2 ≤ c * q.1.2 ^ (-(1 / α))} :=
    measurableSet_le
      (((measurable_meckeHeadS α j).comp (measurable_fst.comp measurable_fst)).add
        ((measurable_meckeTailS α).comp
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
      (measurable_const.mul ((measurable_snd.comp measurable_fst).pow_const _))
  have heq : Function.uncurry (meckeP α c j) = fun q : (Fin j → ℝ) × ℝ =>
      ∫⁻ e', ({p : ((Fin j → ℝ) × ℝ) × (ℕ → ℝ) |
        meckeHeadS α j p.1.1 + meckeTailS α p.1.2 p.2 ≤ c * p.1.2 ^ (-(1 / α))}).indicator 1 (q, e')
        ∂arrivalLaw := by
    funext ⟨x, y⟩
    have hpre : {e' : ℕ → ℝ | meckeHeadS α j x + meckeTailS α y e' ≤ c * y ^ (-(1 / α))} =
        Prod.mk (x, y) ⁻¹' {q : ((Fin j → ℝ) × ℝ) × (ℕ → ℝ) |
          meckeHeadS α j q.1.1 + meckeTailS α q.1.2 q.2 ≤ c * q.1.2 ^ (-(1 / α))} := rfl
    change arrivalLaw {e' | meckeHeadS α j x + meckeTailS α y e' ≤ c * y ^ (-(1 / α))} = _
    rw [hpre, ← lintegral_indicator_one (hset.preimage measurable_prodMk_left)]
    rfl
  rw [heq]
  exact Measurable.lintegral_prod_right' (measurable_one.indicator hset)

private lemma measurable_meckeP_right (α c : ℝ) (j : ℕ) (x : Fin j → ℝ) :
    Measurable (meckeP α c j x) := by
  convert (measurable_meckeP α c j).comp (measurable_prodMk_left (x := x)) using 1
  funext y; rfl

private lemma mecke_founderSum_term {α f : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hf₀ : 0 < f) (hf₁ : f < 1) (j : ℕ) :
    arrivalLaw {e | f * founderSum 1 α e ≤ founderPoint 1 α e j} =
      ∫⁻ y in Ioi (0 : ℝ),
        arrivalLaw {e | arrT j e ≤ y ∧ y < arrT (j + 1) e ∧
          founderSum 1 α e ≤ (1 / f - 1) * y ^ (-(1 / α))} := by
  have := isProbabilityMeasure_expMeasure (one_pos : (0 : ℝ) < 1)
  let c : ℝ := 1 / f - 1
  have hc_pos : 0 < c := sub_pos.2 ((one_lt_div hf₀).mpr hf₁)
  let headS := meckeHeadS α j
  let tailS := meckeTailS α
  let P := meckeP α c j
  have hhead_meas : Measurable headS := measurable_meckeHeadS α j
  have htail_meas : Measurable (Function.uncurry tailS) := measurable_meckeTailS α
  have hP_meas : Measurable (Function.uncurry P) := measurable_meckeP α c j
  let μj : Measure (Fin j → ℝ) := Measure.pi fun _ : Fin j => expMeasure (1 : ℝ)
  have hLHS : arrivalLaw {e | f * founderSum 1 α e ≤ founderPoint 1 α e j} =
      ∫⁻ x, (∫⁻ y in Ioi (∑ r : Fin j, x r),
        ENNReal.ofReal (Real.exp (-(y - ∑ r : Fin j, x r))) * P x y) ∂μj := by
    let S_all : Set ((Fin j → ℝ) × (ℝ × (ℕ → ℝ))) :=
      {q | headS q.1 + tailS ((∑ r : Fin j, q.1 r) + q.2.1) q.2.2 ≤
        c * ((∑ r : Fin j, q.1 r) + q.2.1) ^ (-(1 / α))}
    have hS_meas : MeasurableSet S_all := by
      have hs : Measurable fun q : (Fin j → ℝ) × (ℝ × (ℕ → ℝ)) =>
          (∑ r : Fin j, q.1 r) + q.2.1 :=
        (Finset.measurable_sum _ fun r _ => (measurable_pi_apply r).comp measurable_fst).add
          (measurable_fst.comp measurable_snd)
      exact measurableSet_le
        ((hhead_meas.comp measurable_fst).add
          (htail_meas.comp (hs.prodMk (measurable_snd.comp measurable_snd))))
        (measurable_const.mul (hs.pow_const _))
    have hsplit_meas : Measurable (fun e : ℕ → ℝ =>
        ((fun r : Fin j => e r.1), (e j, fun k : ℕ => e (j + 1 + k)))) :=
      (Measurable.of_eval fun r : Fin j => measurable_pi_apply r.1).prodMk
        ((measurable_pi_apply j).prodMk
          (Measurable.of_eval fun k => measurable_pi_apply (j + 1 + k)))
    have hae_eq : ({e : ℕ → ℝ | f * founderSum 1 α e ≤ founderPoint 1 α e j} :
        Set (ℕ → ℝ)) =ᵐ[arrivalLaw]
        (fun e : ℕ → ℝ => ((fun r : Fin j => e r.1),
          (e j, fun k : ℕ => e (j + 1 + k)))) ⁻¹' S_all := by
      filter_upwards [ae_arrivalLaw_pos, ae_summable_founderPoint hα₀ hα₁ one_pos] with e hpos hsum
      simp only [mem_ofPred_eq, mem_preimage, S_all]
      have hdecomp : founderSum 1 α e =
          headS (fun r : Fin j => e r.1) + founderPoint 1 α e j +
            tailS ((∑ r : Fin j, e r.1) + e j) (fun k => e (j + 1 + k)) := by
        unfold founderSum
        rw [← hsum.sum_add_tsum_nat_add (j + 1), Finset.sum_range_succ]
        have hhead_eq : ∑ r ∈ Finset.range j, founderPoint 1 α e r =
            headS (fun r : Fin j => e r.1) := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun r _ => ?_
          simp only [founderPoint, div_one, PoissonProcess.arrivalTime]
          congr 1
          exact (Finset.sum_attach (Finset.range (r.1 + 1)) fun m => e m).symm
        have htail_eq : ∑' m : ℕ, founderPoint 1 α e (m + (j + 1)) =
            tailS ((∑ r : Fin j, e r.1) + e j) (fun k => e (j + 1 + k)) := by
          refine tsum_congr fun m => ?_
          simp only [founderPoint, div_one]
          congr 2
          unfold arrT PoissonProcess.arrivalTime
          rw [show m + (j + 1) + 1 = (j + 1) + (m + 1) by omega,
            Finset.sum_range_add, Finset.sum_range_succ, Fin.sum_univ_eq_sum_range]
        rw [hhead_eq, htail_eq]
      have hpt_eq : founderPoint 1 α e j = ((∑ r : Fin j, e r.1) + e j) ^ (-(1 / α)) := by
        simp only [founderPoint, div_one, PoissonProcess.arrivalTime, Finset.sum_range_succ,
          Fin.sum_univ_eq_sum_range]
      rw [hdecomp, hpt_eq]
      constructor
      · intro h
        have : f * (headS (fun r : Fin j => e r.1) +
            tailS ((∑ r : Fin j, e r.1) + e j) (fun k => e (j + 1 + k))) ≤
            (1 - f) * ((∑ r : Fin j, e r.1) + e j) ^ (-(1 / α)) := by linarith
        have hdiv := (le_div_iff₀' hf₀).mpr (by linarith :
          f * (headS (fun r : Fin j => e r.1) +
            tailS ((∑ r : Fin j, e r.1) + e j) (fun k => e (j + 1 + k))) ≤
            (1 - f) * ((∑ r : Fin j, e r.1) + e j) ^ (-(1 / α)))
        refine hdiv.trans_eq ?_
        dsimp only [c]; field_simp [hf₀.ne']
      · intro h
        have hmul := mul_le_mul_of_nonneg_left h hf₀.le
        have : f * (c * ((∑ r : Fin j, e r.1) + e j) ^ (-(1 / α))) =
            (1 - f) * ((∑ r : Fin j, e r.1) + e j) ^ (-(1 / α)) := by
          dsimp only [c]; field_simp [hf₀.ne']
        linarith
    rw [measure_congr hae_eq, ← Measure.map_apply hsplit_meas hS_meas,
      arrivalLaw_split_head_mid_tail j, Measure.prod_apply hS_meas]
    refine lintegral_congr fun x => ?_
    rw [Measure.prod_apply (hS_meas.preimage measurable_prodMk_left)]
    change ∫⁻ t : ℝ, P x ((∑ r : Fin j, x r) + t) ∂(expMeasure (1 : ℝ)) = _
    have hP_t : Measurable fun t : ℝ => P x ((∑ r : Fin j, x r) + t) := by
      convert (measurable_meckeP_right α c j x).comp
        (measurable_const_add (∑ r : Fin j, x r)) using 1
      funext t; rfl
    rw [lintegral_expMeasure_one hP_t]
    let s : ℝ := ∑ r : Fin j, x r
    have hshift : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) * P x (s + t) =
        ∫⁻ y in Ioi s, ENNReal.ofReal (Real.exp (-(y - s))) * P x y := by
      have h1 := MeasureTheory.lintegral_add_left_eq_self (μ := volume)
        (fun t => (Ioi (0 : ℝ)).indicator
          (fun u => ENNReal.ofReal (Real.exp (-u)) * P x (s + u)) t) (-s)
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi, ← h1]
      congr 1; funext y
      by_cases hy : s < y
      · have hpos : 0 < y - s := sub_pos.2 hy
        simp only [mem_Ioi, hy, Set.indicator_of_mem, neg_add_eq_sub, hpos, add_sub_cancel]
      · have hnp : ¬ 0 < y - s := by linarith
        simp only [mem_Ioi, hy, Set.indicator_of_notMem, neg_add_eq_sub, hnp, not_false_eq_true]
    exact hshift
  -- Compute RHS
  have hRHS : ∀ y : ℝ, 0 < y →
      arrivalLaw {e | arrT j e ≤ y ∧ y < arrT (j + 1) e ∧
          founderSum 1 α e ≤ c * y ^ (-(1 / α))} =
        ∫⁻ x, (Iio y).indicator (fun _ =>
          ENNReal.ofReal (Real.exp (-(y - ∑ r : Fin j, x r))) * P x y) (∑ r : Fin j, x r) ∂μj := by
    intro y hy
    let R_y : Set ((Fin j → ℝ) × (ℝ × (ℕ → ℝ))) :=
      {q | (∑ r : Fin j, q.1 r) < y ∧ y < (∑ r : Fin j, q.1 r) + q.2.1 ∧
        headS q.1 + tailS y (fun k =>
          Nat.casesOn (motive := fun _ => ℝ) k ((∑ r : Fin j, q.1 r) + q.2.1 - y) q.2.2) ≤
          c * y ^ (-(1 / α))}
    have hsplit_meas : Measurable (fun e : ℕ → ℝ =>
        ((fun r : Fin j => e r.1), (e j, fun k : ℕ => e (j + 1 + k)))) :=
      (Measurable.of_eval fun r : Fin j => measurable_pi_apply r.1).prodMk
        ((measurable_pi_apply j).prodMk
          (Measurable.of_eval fun k => measurable_pi_apply (j + 1 + k)))
    have hR_meas : MeasurableSet R_y := by
      have hs : Measurable fun q : (Fin j → ℝ) × (ℝ × (ℕ → ℝ)) => ∑ r : Fin j, q.1 r :=
        Finset.measurable_sum _ fun r _ => (measurable_pi_apply r).comp measurable_fst
      have hst : Measurable fun q : (Fin j → ℝ) × (ℝ × (ℕ → ℝ)) =>
          (∑ r : Fin j, q.1 r) + q.2.1 := hs.add (measurable_fst.comp measurable_snd)
      have hcons : Measurable fun q : (Fin j → ℝ) × (ℝ × (ℕ → ℝ)) =>
          fun k : ℕ =>
            Nat.casesOn (motive := fun _ => ℝ) k ((∑ r : Fin j, q.1 r) + q.2.1 - y) q.2.2 :=
        Measurable.of_eval fun k => by
          cases k with
          | zero => exact hst.sub measurable_const
          | succ m => exact (measurable_pi_apply m).comp (measurable_snd.comp measurable_snd)
      exact (measurableSet_lt hs measurable_const).inter
        ((measurableSet_lt measurable_const hst).inter
          (measurableSet_le ((hhead_meas.comp measurable_fst).add
            (htail_meas.comp (measurable_const.prodMk hcons))) measurable_const))
    have hae_ne : ∀ᵐ e ∂arrivalLaw, arrT j e ≠ y := by
      cases j with
      | zero =>
        refine ae_of_all _ fun e => ?_
        simp only [arrT, PoissonProcess.arrivalTime_zero]; exact hy.ne
      | succ m =>
        have hlaw := PoissonProcess.hasLaw_arrivalTime one_pos hasLaw_arrivalLaw_coord
          iIndepFun_arrivalLaw m
        have hsing : arrivalLaw {e | arrT (m + 1) e = y} = 0 := by
          change arrivalLaw (arrT (m + 1) ⁻¹' {y}) = 0
          rw [← Measure.map_apply (measurable_arrT (m + 1)) (MeasurableSet.singleton y)]
          change (Measure.map (PoissonProcess.arrivalTime (fun i e => e i) (m + 1))
            arrivalLaw) {y} = 0
          rw [hlaw.map_eq]
          unfold gammaMeasure
          rw [withDensity_apply _ (MeasurableSet.singleton y),
            Measure.restrict_eq_zero.mpr (by simp), lintegral_zero_measure]
        rwa [ae_iff, show {e | ¬ arrT (m + 1) e ≠ y} = {e | arrT (m + 1) e = y} by ext; simp]
    have hae_eq : ({e : ℕ → ℝ | arrT j e ≤ y ∧ y < arrT (j + 1) e ∧
          founderSum 1 α e ≤ c * y ^ (-(1 / α))} : Set (ℕ → ℝ)) =ᵐ[arrivalLaw]
        (fun e : ℕ → ℝ => ((fun r : Fin j => e r.1),
          (e j, fun k : ℕ => e (j + 1 + k)))) ⁻¹' R_y := by
      filter_upwards [ae_arrivalLaw_pos, ae_summable_founderPoint hα₀ hα₁ one_pos, hae_ne] with
        e hpos hsum hne
      simp only [mem_ofPred_eq, mem_preimage, R_y]
      have hj_eq : arrT j e = ∑ r : Fin j, e r.1 := by
        unfold arrT PoissonProcess.arrivalTime; exact (Fin.sum_univ_eq_sum_range _ j).symm
      have hj1_eq : arrT (j + 1) e = (∑ r : Fin j, e r.1) + e j := by
        unfold arrT PoissonProcess.arrivalTime
        rw [Finset.sum_range_succ, Fin.sum_univ_eq_sum_range]
      have hdecomp : founderSum 1 α e =
          headS (fun r : Fin j => e r.1) +
            tailS y (fun k => Nat.casesOn (motive := fun _ => ℝ) k ((∑ r : Fin j, e r.1) + e j - y)
              (fun m => e (j + 1 + m))) := by
        unfold founderSum
        rw [← hsum.sum_add_tsum_nat_add j]
        have hhead_eq : ∑ r ∈ Finset.range j, founderPoint 1 α e r =
            headS (fun r : Fin j => e r.1) := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun r _ => ?_
          simp only [founderPoint, div_one, PoissonProcess.arrivalTime]
          congr 1
          exact (Finset.sum_attach (Finset.range (r.1 + 1)) fun m => e m).symm
        have htail_eq : ∑' m : ℕ, founderPoint 1 α e (m + j) =
            tailS y (fun k => Nat.casesOn (motive := fun _ => ℝ) k ((∑ r : Fin j, e r.1) + e j - y)
              (fun m => e (j + 1 + m))) := by
          refine tsum_congr fun m => ?_
          simp only [founderPoint, div_one]
          congr 2
          unfold arrT PoissonProcess.arrivalTime
          rw [show m + j + 1 = (j + 1) + m by omega, Finset.sum_range_add,
            Finset.sum_range_succ, Fin.sum_univ_eq_sum_range, Finset.sum_range_succ']
          change (∑ x ∈ Finset.range j, e x) + e j + ∑ x ∈ Finset.range m, e (j + 1 + x) =
            y + ((∑ x ∈ Finset.range m, e (j + 1 + x)) + ((∑ x ∈ Finset.range j, e x) + e j - y))
          ring
        rw [hhead_eq, htail_eq]
      rw [hj_eq, hj1_eq, hdecomp]
      constructor
      · rintro ⟨hle, hlt, hsum_le⟩
        exact ⟨lt_of_le_of_ne hle (by rwa [← hj_eq]), hlt, hsum_le⟩
      · rintro ⟨hlt1, hlt2, hsum_le⟩
        exact ⟨hlt1.le, hlt2, hsum_le⟩
    rw [measure_congr hae_eq, ← Measure.map_apply hsplit_meas hR_meas,
      arrivalLaw_split_head_mid_tail j, Measure.prod_apply hR_meas]
    refine lintegral_congr fun x => ?_
    let s : ℝ := ∑ r : Fin j, x r
    by_cases hsy : s < y
    · rw [Set.indicator_of_mem hsy]
      rw [Measure.prod_apply (hR_meas.preimage measurable_prodMk_left)]
      have hinner_meas : Measurable fun t : ℝ =>
          arrivalLaw {e' | s < y ∧ y < s + t ∧
            headS x + tailS y (fun k => Nat.casesOn (motive := fun _ => ℝ) k (s + t - y) e') ≤
              c * y ^ (-(1 / α))} := by
        have hm := Measurable.lintegral_prod_right' (ν := arrivalLaw)
          (measurable_one.indicator (hR_meas.preimage (measurable_prodMk_left (x := x))))
        convert hm using 1
        funext t
        have hpre_t : {e' : ℕ → ℝ | s < y ∧ y < s + t ∧
            headS x + tailS y (fun k => Nat.casesOn (motive := fun _ => ℝ) k (s + t - y) e') ≤
              c * y ^ (-(1 / α))} =
            Prod.mk t ⁻¹' (Prod.mk x ⁻¹' R_y) := rfl
        rw [hpre_t, ← lintegral_indicator_one
          ((hR_meas.preimage measurable_prodMk_left).preimage measurable_prodMk_left)]
        rfl
      change ∫⁻ t : ℝ, arrivalLaw {e' | s < y ∧ y < s + t ∧
          headS x + tailS y (fun k => Nat.casesOn (motive := fun _ => ℝ) k (s + t - y) e') ≤
            c * y ^ (-(1 / α))} ∂(expMeasure (1 : ℝ)) = _
      rw [lintegral_expMeasure_one hinner_meas]
      have hcut : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) *
          arrivalLaw {e' | s < y ∧ y < s + t ∧
            headS x + tailS y (fun k => Nat.casesOn (motive := fun _ => ℝ) k (s + t - y) e') ≤
              c * y ^ (-(1 / α))} =
          ∫⁻ t in Ioi (y - s), ENNReal.ofReal (Real.exp (-t)) *
            arrivalLaw {e' | headS x +
              tailS y (fun k => Nat.casesOn (motive := fun _ => ℝ) k (s + t - y) e') ≤
              c * y ^ (-(1 / α))} := by
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
        congr 1; funext t
        by_cases ht : y - s < t
        · have ht0 : 0 < t := lt_trans (sub_pos.2 hsy) ht
          have hst : y < s + t := by linarith
          simp only [mem_Ioi, ht, ht0, Set.indicator_of_mem, hsy, hst, true_and]
        · have hnst : ¬ y < s + t := by linarith
          by_cases ht0 : 0 < t
          · simp only [mem_Ioi, ht, ht0, Set.indicator_of_mem, Set.indicator_of_notMem,
              not_false_eq_true, hnst, false_and, and_false, ofPred_false, measure_empty, mul_zero]
          · simp only [mem_Ioi, ht, ht0, Set.indicator_of_notMem, not_false_eq_true]
      rw [hcut]
      have hshift : ∫⁻ t in Ioi (y - s), ENNReal.ofReal (Real.exp (-t)) *
          arrivalLaw {e' | headS x +
            tailS y (fun k => Nat.casesOn (motive := fun _ => ℝ) k (s + t - y) e') ≤
            c * y ^ (-(1 / α))} =
          ENNReal.ofReal (Real.exp (-(y - s))) *
            ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u)) *
              arrivalLaw {e' | headS x +
                tailS y (fun k => Nat.casesOn (motive := fun _ => ℝ) k u e') ≤
                c * y ^ (-(1 / α))} := by
        have h1 := MeasureTheory.lintegral_add_left_eq_self (μ := volume)
          (fun t => (Ioi (y - s)).indicator
            (fun t => ENNReal.ofReal (Real.exp (-t)) *
              arrivalLaw {e' | headS x +
                tailS y (fun k => Nat.casesOn (motive := fun _ => ℝ) k (s + t - y) e') ≤
                c * y ^ (-(1 / α))}) t) (y - s)
        rw [← lintegral_indicator measurableSet_Ioi, ← h1,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator measurableSet_Ioi]
        congr 1; funext u
        by_cases hu : 0 < u
        · have hmem : y - s < (y - s) + u := by linarith
          simp only [mem_Ioi, hu, hmem, Set.indicator_of_mem]
          rw [show s + ((y - s) + u) - y = u by ring,
            show -((y - s) + u) = -(y - s) + -u by ring,
            Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
        · have hnm : ¬ y - s < (y - s) + u := by linarith
          simp only [mem_Ioi, hu, hnm, Set.indicator_of_notMem, not_false_eq_true]
      rw [hshift]
      congr 1
      have hm_cons : Measurable fun p : ℝ × (ℕ → ℝ) =>
          fun k : ℕ => Nat.casesOn (motive := fun _ => ℝ) k p.1 p.2 :=
        Measurable.of_eval fun k => by
          cases k with
          | zero => exact measurable_fst
          | succ n => exact (measurable_pi_apply n).comp measurable_snd
      have hmeas_u : Measurable fun u : ℝ =>
          arrivalLaw {e' | headS x +
            tailS y (fun k => Nat.casesOn (motive := fun _ => ℝ) k u e') ≤
            c * y ^ (-(1 / α))} := by
        let S' : Set (ℝ × (ℕ → ℝ)) :=
          {p | headS x + tailS y (fun k => Nat.casesOn (motive := fun _ => ℝ) k p.1 p.2) ≤
            c * y ^ (-(1 / α))}
        have hS' : MeasurableSet S' :=
          measurableSet_le
            (measurable_const.add (htail_meas.comp (measurable_const.prodMk hm_cons)))
            measurable_const
        have heq : (fun u : ℝ => arrivalLaw {e' | headS x +
            tailS y (fun k => Nat.casesOn (motive := fun _ => ℝ) k u e') ≤
            c * y ^ (-(1 / α))}) = fun u => ∫⁻ e', S'.indicator 1 (u, e') ∂arrivalLaw := by
          funext u
          have hpre_u : {e' : ℕ → ℝ | headS x +
              tailS y (fun k => Nat.casesOn (motive := fun _ => ℝ) k u e') ≤
              c * y ^ (-(1 / α))} = Prod.mk u ⁻¹' S' := rfl
          rw [hpre_u, ← lintegral_indicator_one (hS'.preimage measurable_prodMk_left)]
          rfl
        rw [heq]
        exact Measurable.lintegral_prod_right' (measurable_one.indicator hS')
      rw [← lintegral_expMeasure_one hmeas_u]
      let S'' : Set (ℕ → ℝ) := {e' : ℕ → ℝ | headS x + tailS y e' ≤ c * y ^ (-(1 / α))}
      have hS'' : MeasurableSet S'' :=
        measurableSet_le
          (measurable_const.add (htail_meas.comp (measurable_const.prodMk measurable_id)))
          measurable_const
      change ∫⁻ t : ℝ, arrivalLaw (Prod.mk t ⁻¹' ((fun p : ℝ × (ℕ → ℝ) =>
        fun k : ℕ => Nat.casesOn (motive := fun _ => ℝ) k p.1 p.2) ⁻¹' S''))
          ∂(expMeasure (1 : ℝ)) = _
      rw [← Measure.prod_apply (hS''.preimage hm_cons), ← Measure.map_apply hm_cons hS'',
        arrivalLaw_cons]
      rfl
    · rw [Set.indicator_of_notMem hsy]
      have hempty : Prod.mk x ⁻¹' R_y = ∅ := by
        ext ⟨t, e'⟩; simp [R_y, s, hsy]
      rw [hempty, measure_empty]
  rw [hLHS, setLIntegral_congr_fun measurableSet_Ioi hRHS]
  -- Swap `∫⁻ y in Ioi 0` and `∫⁻ x ∂μj` by Tonelli!
  have hton := lintegral_lintegral_swap (μ := volume.restrict (Ioi (0 : ℝ))) (ν := μj)
    (f := fun y x => (Iio y).indicator (fun _ =>
      ENNReal.ofReal (Real.exp (-(y - ∑ r : Fin j, x r))) * P x y) (∑ r : Fin j, x r)) ?_
  · rw [hton]
    refine lintegral_congr_ae ?_
    have hae_pos_j : ∀ᵐ x ∂μj, ∀ r : Fin j, 0 < x r := by
      rw [ae_all_iff]
      intro r
      have hcoord : μj.map (fun x : Fin j → ℝ => x r) = expMeasure (1 : ℝ) :=
        (MeasureTheory.measurePreserving_eval (fun _ : Fin j => expMeasure (1 : ℝ)) r).map_eq
      have h0 : μj {x : Fin j → ℝ | ¬ 0 < x r} = 0 := by
        have hmeas_np : MeasurableSet {t : ℝ | ¬ 0 < t} :=
          (measurableSet_lt measurable_const measurable_id).compl
        change μj ((fun x : Fin j → ℝ => x r) ⁻¹' {t | ¬ 0 < t}) = 0
        rw [← Measure.map_apply (measurable_pi_apply r) hmeas_np, hcoord]
        unfold expMeasure gammaMeasure gammaPDF
        rw [withDensity_apply _ hmeas_np]
        have hzero : ∀ᵐ t ∂(volume.restrict {t : ℝ | ¬ 0 < t}),
            ENNReal.ofReal (gammaPDFReal 1 1 t) = 0 := by
          have hset_eq : ({t : ℝ | ¬ 0 < t} : Set ℝ) = Iic 0 := by ext t; simp
          rw [hset_eq, Measure.restrict_congr_set Iio_ae_eq_Iic.symm]
          filter_upwards [ae_restrict_mem measurableSet_Iio] with t ht
          have hnt : ¬ (0 : ℝ) ≤ t := not_le.mpr ht
          simp [gammaPDFReal, hnt]
        rw [lintegral_congr_ae hzero, lintegral_zero]
      rwa [ae_iff]
    filter_upwards [hae_pos_j] with x hx
    have hs_nonneg : 0 ≤ ∑ r : Fin j, x r := Finset.sum_nonneg fun r _ => (hx r).le
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
    congr 1; funext y
    by_cases hy : ∑ r : Fin j, x r < y
    · have hy0 : 0 < y := lt_of_le_of_lt hs_nonneg hy
      simp only [mem_Ioi, mem_Iio, hy, hy0, Set.indicator_of_mem]
    · by_cases hy0 : 0 < y
      · simp only [mem_Ioi, mem_Iio, hy, hy0, Set.indicator_of_mem, Set.indicator_of_notMem,
          not_false_eq_true]
      · simp only [mem_Ioi, hy, hy0, Set.indicator_of_notMem, not_false_eq_true]
  · have hs : Measurable fun p : ℝ × (Fin j → ℝ) => ∑ r : Fin j, p.2 r :=
      Finset.measurable_sum _ fun r _ => (measurable_pi_apply r).comp measurable_snd
    have hP_swap : Measurable fun p : ℝ × (Fin j → ℝ) => P p.2 p.1 := by
      convert (measurable_meckeP α c j).comp measurable_swap using 1
      funext ⟨y, x⟩; rfl
    have hm1 : Measurable fun p : ℝ × (Fin j → ℝ) =>
        ENNReal.ofReal (Real.exp (-(p.1 - ∑ r : Fin j, p.2 r))) * P p.2 p.1 :=
      (Real.measurable_exp.comp (measurable_fst.sub hs).neg).ennreal_ofReal.mul hP_swap
    let S_yx : Set (ℝ × (Fin j → ℝ)) := {p | ∑ r : Fin j, p.2 r < p.1}
    have hset : MeasurableSet S_yx := measurableSet_lt hs measurable_fst
    have hrew : (Function.uncurry fun (y : ℝ) (x : Fin j → ℝ) => (Iio y).indicator (fun _ =>
        ENNReal.ofReal (Real.exp (-(y - ∑ r : Fin j, x r))) * P x y) (∑ r : Fin j, x r)) =
        S_yx.indicator (fun p => ENNReal.ofReal (Real.exp (-(p.1 - ∑ r : Fin j, p.2 r))) *
          P p.2 p.1) := by
      funext ⟨y, x⟩
      by_cases h : ∑ r : Fin j, x r < y
      · simp only [Function.uncurry, Set.indicator, S_yx, mem_ofPred_eq, mem_Iio, h, ↓reduceIte]
      · simp only [Function.uncurry, Set.indicator, S_yx, mem_ofPred_eq, mem_Iio, h, ↓reduceIte]
    change AEMeasurable (Function.uncurry fun (y : ℝ) (x : Fin j → ℝ) =>
      (Iio y).indicator (fun _ =>
        ENNReal.ofReal (Real.exp (-(y - ∑ r : Fin j, x r))) * P x y) (∑ r : Fin j, x r)) _
    rw [hrew]
    exact (hm1.indicator hset).aemeasurable

/-- **Expected number of founder mutations (Eq. (4)).** Let `0 < α < 1`, `0 < C` and
`0 < f < 1`. Under `arrivalLaw`, the expected number of points `ξ_j = founderPoint C α e j` of
the Poisson process on `(0, ∞)` with `ρ̄(x, ∞) = C x^{-α}` that are at least `f` times their sum
(`founderCount C α f`) is `SFS_{1A}(f) = founderSFS α f = sin (π α) / (π α) · (1 / f - 1)^α`.
With `C = c_α V₀` these are the type-1 families of Theorem 1, each founded by one advantageous
(type 1A) mutation, and the count is the number of type 1A mutations with frequency at least `f`
in the type-1 population.

Source: H.-R. Tung, R. Durrett, PLoS Comput. Biol. 17 (2021) e1008701, Site frequency spectrum,
Eq. (4). -/
public theorem lintegral_founderCount {α C f : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hC : 0 < C) (hf₀ : 0 < f) (hf₁ : f < 1) :
    ∫⁻ e, (founderCount C α f e : ℝ≥0∞) ∂arrivalLaw = ENNReal.ofReal (founderSFS α f) := by
  have hscale : (fun e : ℕ → ℝ => (founderCount C α f e : ℝ≥0∞)) =ᵐ[arrivalLaw]
      fun e => (founderCount 1 α f e : ℝ≥0∞) := by
    filter_upwards [ae_arrivalLaw_pos] with e hpos
    rw [founderCount_scale hC α f (fun k => (hpos k).le)]
  rw [lintegral_congr_ae hscale]
  have henc : ∀ e : ℕ → ℝ, (founderCount 1 α f e : ℝ≥0∞) =
      ∑' j : ℕ, ({e' : ℕ → ℝ | f * founderSum 1 α e' ≤ founderPoint 1 α e' j}).indicator 1 e := by
    intro e
    unfold founderCount
    rw [← ENNReal.tsum_set_one]
    exact tsum_subtype _ fun _ => (1 : ℝ≥0∞)
  simp_rw [henc]
  have hmeas_j : ∀ j : ℕ, MeasurableSet {e : ℕ → ℝ | f * founderSum 1 α e ≤ founderPoint 1 α e j} :=
    fun j => measurableSet_le (measurable_const.mul (measurable_founderSum 1 α))
      (measurable_founderPoint 1 α j)
  rw [lintegral_tsum fun j => (measurable_one.indicator (hmeas_j j)).aemeasurable]
  simp_rw [lintegral_indicator_one (hmeas_j _), mecke_founderSum_term hα₀ hα₁ hf₀ hf₁]
  let c : ℝ := 1 / f - 1
  have hc_pos : 0 < c := sub_pos.2 ((one_lt_div hf₀).mpr hf₁)
  have hmeas_y : ∀ j : ℕ, Measurable fun y : ℝ =>
      arrivalLaw {e | arrT j e ≤ y ∧ y < arrT (j + 1) e ∧
        founderSum 1 α e ≤ c * y ^ (-(1 / α))} := fun j => by
    let S : Set (ℝ × (ℕ → ℝ)) :=
      {p | arrT j p.2 ≤ p.1 ∧ p.1 < arrT (j + 1) p.2 ∧
        founderSum 1 α p.2 ≤ c * p.1 ^ (-(1 / α))}
    have hS : MeasurableSet S :=
      (measurableSet_le ((measurable_arrT j).comp measurable_snd) measurable_fst).inter
        ((measurableSet_lt measurable_fst ((measurable_arrT (j + 1)).comp measurable_snd)).inter
          (measurableSet_le ((measurable_founderSum 1 α).comp measurable_snd)
            (measurable_const.mul (measurable_fst.pow_const _))))
    have heq : (fun y : ℝ => arrivalLaw {e | arrT j e ≤ y ∧ y < arrT (j + 1) e ∧
        founderSum 1 α e ≤ c * y ^ (-(1 / α))}) = fun y =>
        ∫⁻ e, S.indicator 1 (y, e) ∂arrivalLaw := by
      funext y
      have hpre : {e : ℕ → ℝ | arrT j e ≤ y ∧ y < arrT (j + 1) e ∧
          founderSum 1 α e ≤ c * y ^ (-(1 / α))} = Prod.mk y ⁻¹' S := rfl
      rw [hpre, ← lintegral_indicator_one (hS.preimage measurable_prodMk_left)]
      rfl
    rw [heq]
    exact Measurable.lintegral_prod_right' (measurable_one.indicator hS)
  change ∑' j : ℕ, ∫⁻ y in Ioi (0 : ℝ),
      arrivalLaw {e | arrT j e ≤ y ∧ y < arrT (j + 1) e ∧
        founderSum 1 α e ≤ c * y ^ (-(1 / α))} = _
  rw [← lintegral_tsum fun j => (hmeas_y j).aemeasurable]
  have hsum_y : ∀ y ∈ Ioi (0 : ℝ),
      ∑' j : ℕ, arrivalLaw {e | arrT j e ≤ y ∧ y < arrT (j + 1) e ∧
          founderSum 1 α e ≤ c * y ^ (-(1 / α))} =
        arrivalLaw {e | founderSum 1 α e ≤ c * y ^ (-(1 / α))} := by
    intro y hy
    let P_pos : Set (ℕ → ℝ) := {e | ∀ k : ℕ, 0 < e k}
    have hP_meas : MeasurableSet P_pos := by
      have : P_pos = ⋂ k : ℕ, {e : ℕ → ℝ | 0 < e k} := by ext e; simp [P_pos]
      rw [this]
      exact MeasurableSet.iInter fun k => measurableSet_lt measurable_const (measurable_pi_apply k)
    have hterm_pos : ∀ j : ℕ,
        arrivalLaw {e | arrT j e ≤ y ∧ y < arrT (j + 1) e ∧
          founderSum 1 α e ≤ c * y ^ (-(1 / α))} =
        arrivalLaw ({e | arrT j e ≤ y ∧ y < arrT (j + 1) e ∧
          founderSum 1 α e ≤ c * y ^ (-(1 / α))} ∩ P_pos) := fun j => by
      refine measure_congr ?_
      filter_upwards [ae_arrivalLaw_pos] with e hpos
      simp [P_pos, hpos]
    simp_rw [hterm_pos]
    have hdisj : Pairwise fun m n : ℕ =>
        Disjoint ({e : ℕ → ℝ | arrT m e ≤ y ∧ y < arrT (m + 1) e ∧
          founderSum 1 α e ≤ c * y ^ (-(1 / α))} ∩ P_pos)
        ({e : ℕ → ℝ | arrT n e ≤ y ∧ y < arrT (n + 1) e ∧
          founderSum 1 α e ≤ c * y ^ (-(1 / α))} ∩ P_pos) := by
      intro m n hmn
      rw [Set.disjoint_left]
      rintro e ⟨⟨hm1, hm2, _⟩, hpos⟩ ⟨⟨hn1, hn2, _⟩, _⟩
      rcases lt_or_gt_of_ne hmn with hlt | hlt
      · have hle : arrT (m + 1) e ≤ arrT n e :=
          PoissonProcess.arrivalTime_mono _ e (fun k => (hpos k).le) hlt
        linarith
      · have hle : arrT (n + 1) e ≤ arrT m e :=
          PoissonProcess.arrivalTime_mono _ e (fun k => (hpos k).le) hlt
        linarith
    have hmeas_part : ∀ j : ℕ, MeasurableSet
        ({e : ℕ → ℝ | arrT j e ≤ y ∧ y < arrT (j + 1) e ∧
          founderSum 1 α e ≤ c * y ^ (-(1 / α))} ∩ P_pos) := fun j =>
      ((measurableSet_le (measurable_arrT j) measurable_const).inter
        ((measurableSet_lt measurable_const (measurable_arrT (j + 1))).inter
          (measurableSet_le (measurable_founderSum 1 α) measurable_const))).inter hP_meas
    rw [← measure_iUnion hdisj hmeas_part]
    refine measure_congr ?_
    filter_upwards [ae_arrivalLaw_pos, ae_arrivalLaw_linear_lower] with e hpos hlin
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨j, ⟨_, _, h⟩, _⟩; exact h
    · intro h
      have hex : ∃ k : ℕ, y < arrT k e := by
        rw [Filter.eventually_atTop] at hlin
        obtain ⟨K, hK⟩ := hlin
        obtain ⟨N, hN⟩ := exists_nat_gt (2 * y)
        refine ⟨max K N + 1, ?_⟩
        have h1 := hK (max K N) (le_max_left _ _)
        have h2 : (N : ℝ) ≤ ((max K N : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_right K N)
        linarith
      let k₀ := Nat.find hex
      have hk₀ : y < arrT k₀ e := Nat.find_spec hex
      have hk₀_pos : 0 < k₀ := by
        by_contra h0
        have h0' : k₀ = 0 := by omega
        rw [h0', arrT, PoissonProcess.arrivalTime_zero] at hk₀
        linarith [mem_Ioi.mp hy]
      refine ⟨k₀ - 1, ⟨?_, ?_, h⟩, hpos⟩
      · have hlt : k₀ - 1 < k₀ := Nat.sub_lt hk₀_pos one_pos
        exact not_lt.mp (Nat.find_min hex hlt)
      · rwa [Nat.sub_add_cancel hk₀_pos]
  rw [setLIntegral_congr_fun measurableSet_Ioi hsum_y]
  -- Swap `∫⁻ y in Ioi 0` and `∫⁻ e ∂arrivalLaw`
  let S_ye : Set (ℝ × (ℕ → ℝ)) := {p | founderSum 1 α p.2 ≤ c * p.1 ^ (-(1 / α))}
  have hS_ye : MeasurableSet S_ye :=
    measurableSet_le ((measurable_founderSum 1 α).comp measurable_snd)
      (measurable_const.mul (measurable_fst.pow_const _))
  have hrew_int : ∀ y : ℝ, arrivalLaw {e | founderSum 1 α e ≤ c * y ^ (-(1 / α))} =
      ∫⁻ e, S_ye.indicator 1 (y, e) ∂arrivalLaw := fun y => by
    have hpre : {e : ℕ → ℝ | founderSum 1 α e ≤ c * y ^ (-(1 / α))} =
        Prod.mk y ⁻¹' S_ye := rfl
    rw [hpre, ← lintegral_indicator_one (hS_ye.preimage measurable_prodMk_left)]
    rfl
  simp_rw [hrew_int]
  rw [lintegral_lintegral_swap (μ := volume.restrict (Ioi (0 : ℝ))) (ν := arrivalLaw)
    (f := fun y e => S_ye.indicator 1 (y, e))
    (measurable_one.indicator hS_ye).aemeasurable]
  have hV_pos : ∀ᵐ e ∂arrivalLaw, 0 < founderSum 1 α e := by
    filter_upwards [ae_arrivalLaw_pos, ae_summable_founderPoint hα₀ hα₁ one_pos] with e hpos hsum
    have h0 : 0 < founderPoint 1 α e 0 := by
      unfold founderPoint
      have : 0 < arrT 1 e := by simpa [arrT, PoissonProcess.arrivalTime] using hpos 0
      exact Real.rpow_pos_of_pos (by simpa [arrT] using this) _
    exact lt_of_lt_of_le h0 (hsum.le_tsum 0 fun j _ => by
      unfold founderPoint
      exact Real.rpow_nonneg (div_nonneg (Finset.sum_nonneg fun k _ => (hpos k).le) zero_le_one) _)
  have hinner_y : (fun e : ℕ → ℝ => ∫⁻ y in Ioi (0 : ℝ), S_ye.indicator 1 (y, e)) =ᵐ[arrivalLaw]
      fun e => ENNReal.ofReal (c ^ α) * ENNReal.ofReal ((founderSum 1 α e) ^ (-α)) := by
    filter_upwards [hV_pos] with e hV
    have hset_y : {y : ℝ | y ∈ Ioi (0 : ℝ) ∧ founderSum 1 α e ≤ c * y ^ (-(1 / α))} =
        Ioc (0 : ℝ) ((c / founderSum 1 α e) ^ α) := by
      ext y
      simp only [mem_ofPred_eq, mem_Ioi, mem_Ioc]
      constructor
      · rintro ⟨hy, hle⟩
        refine ⟨hy, ?_⟩
        have h1 : founderSum 1 α e / c ≤ y ^ (-(1 / α)) := (div_le_iff₀' hc_pos).mpr hle
        rw [Real.rpow_neg hy.le, le_inv_comm₀ (div_pos hV hc_pos) (Real.rpow_pos_of_pos hy _),
          inv_div] at h1
        have h2 := Real.rpow_le_rpow (Real.rpow_pos_of_pos hy _).le h1 hα₀.le
        rwa [← Real.rpow_mul hy.le, one_div_mul_cancel hα₀.ne', Real.rpow_one] at h2
      · rintro ⟨hy, hle⟩
        refine ⟨hy, ?_⟩
        have h1 := Real.rpow_le_rpow hy.le hle (by positivity : 0 ≤ 1 / α)
        rw [← Real.rpow_mul (div_pos hc_pos hV).le, mul_one_div_cancel hα₀.ne',
          Real.rpow_one] at h1
        have h2 : founderSum 1 α e / c ≤ y ^ (-(1 / α)) := by
          rw [Real.rpow_neg hy.le, le_inv_comm₀ (div_pos hV hc_pos) (Real.rpow_pos_of_pos hy _),
            inv_div]
          exact h1
        exact (div_le_iff₀' hc_pos).mp h2
    have hind_eq : ∫⁻ y in Ioi (0 : ℝ), S_ye.indicator 1 (y, e) =
        volume (Ioc (0 : ℝ) ((c / founderSum 1 α e) ^ α)) := by
      have hset_y' : Ioi (0 : ℝ) ∩ (fun y : ℝ => (y, e)) ⁻¹' S_ye =
          Ioc (0 : ℝ) ((c / founderSum 1 α e) ^ α) := hset_y
      have hmeas_int : MeasurableSet (Ioi (0 : ℝ) ∩ (fun y : ℝ => (y, e)) ⁻¹' S_ye) :=
        measurableSet_Ioi.inter (hS_ye.preimage (measurable_id.prodMk measurable_const))
      rw [← hset_y', ← lintegral_indicator_one hmeas_int, ← lintegral_indicator measurableSet_Ioi]
      congr 1; funext y
      by_cases hy : 0 < y
      · by_cases hle : founderSum 1 α e ≤ c * y ^ (-(1 / α))
        · simp [Set.indicator, hy, S_ye]
        · simp [Set.indicator, hy, S_ye]
      · simp [Set.indicator, hy]
    rw [hind_eq, Real.volume_Ioc, sub_zero, Real.div_rpow hc_pos.le hV.le,
      div_eq_mul_inv, ← Real.rpow_neg hV.le, ENNReal.ofReal_mul (Real.rpow_pos_of_pos hc_pos _).le]
  rw [lintegral_congr_ae hinner_y, lintegral_const_mul _
    ((measurable_founderSum 1 α).pow_const _).ennreal_ofReal]
  -- Compute `∫⁻ e, ENNReal.ofReal ((founderSum 1 α e) ^ (-α)) ∂arrivalLaw`
  have hmoment : ∫⁻ e, ENNReal.ofReal ((founderSum 1 α e) ^ (-α)) ∂arrivalLaw =
      ENNReal.ofReal (Real.sin (π * α) / (π * α)) := by
    have hV_rep : (fun e : ℕ → ℝ => ENNReal.ofReal ((founderSum 1 α e) ^ (-α))) =ᵐ[arrivalLaw]
        fun e => ENNReal.ofReal (Real.Gamma α)⁻¹ *
          ∫⁻ lam in Ioi (0 : ℝ),
            ENNReal.ofReal (lam ^ (α - 1) * Real.exp (-(lam * founderSum 1 α e))) := by
      filter_upwards [hV_pos] with e hV
      have hint := integral_rpow_mul_exp_neg_mul_Ioi hα₀ hV
      have hgam_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα₀
      have h1 : (founderSum 1 α e) ^ (-α) = (Real.Gamma α)⁻¹ *
          ∫ lam in Ioi (0 : ℝ), lam ^ (α - 1) * Real.exp (-(lam * founderSum 1 α e)) := by
        have hcomm : (∫ lam in Ioi (0 : ℝ),
              lam ^ (α - 1) * Real.exp (-(lam * founderSum 1 α e))) =
            ∫ lam in Ioi (0 : ℝ), lam ^ (α - 1) * Real.exp (-(founderSum 1 α e * lam)) := by
          congr 1; funext lam; rw [mul_comm lam]
        rw [hcomm, hint, one_div, Real.inv_rpow hV.le, ← Real.rpow_neg hV.le]
        field_simp [hgam_pos.ne']
      rw [h1, ENNReal.ofReal_mul (inv_nonneg.2 hgam_pos.le)]
      congr 1
      rw [ofReal_integral_eq_lintegral_ofReal]
      · have hgam : Integrable (fun u : ℝ => (Ioi (0 : ℝ)).indicator
            (fun x => Real.exp (-x) * x ^ (α - 1)) u) volume :=
          (integrable_indicator_iff measurableSet_Ioi).2 (Real.GammaIntegral_convergent hα₀)
        have hscaled := (hgam.comp_mul_left' hV.ne').const_mul ((founderSum 1 α e) ^ (α - 1))⁻¹
        refine hscaled.integrableOn.congr_fun (fun lam hlam => ?_) measurableSet_Ioi
        have hlam0 : 0 < lam := hlam
        have hmul_pos : 0 < founderSum 1 α e * lam := mul_pos hV hlam0
        simp only [mem_Ioi, hmul_pos, Set.indicator_of_mem]
        rw [Real.mul_rpow hV.le hlam0.le]
        have hne : (founderSum 1 α e) ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos hV _).ne'
        rw [mul_comm (founderSum 1 α e) lam]
        field_simp [hne]
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hlam
        exact mul_nonneg (Real.rpow_nonneg hlam.le _) (Real.exp_pos _).le
    rw [lintegral_congr_ae hV_rep, lintegral_const_mul'' _ (by
      exact (Measurable.lintegral_prod_left' (μ := volume.restrict (Ioi (0 : ℝ)))
        (((measurable_fst.pow_const (α - 1)).mul (Real.measurable_exp.comp
          (measurable_fst.mul ((measurable_founderSum 1 α).comp measurable_snd)).neg)
          ).ennreal_ofReal)).aemeasurable)]
    rw [lintegral_lintegral_swap (μ := arrivalLaw) (ν := volume.restrict (Ioi (0 : ℝ)))
      (f := fun e lam => ENNReal.ofReal (lam ^ (α - 1) * Real.exp (-(lam * founderSum 1 α e))))
      (((measurable_snd.pow_const (α - 1)).mul (Real.measurable_exp.comp
        (measurable_snd.mul ((measurable_founderSum 1 α).comp measurable_fst)).neg)
        ).ennreal_ofReal).aemeasurable]
    have hinner_e : ∀ lam ∈ Ioi (0 : ℝ),
        ∫⁻ e, ENNReal.ofReal (lam ^ (α - 1) * Real.exp (-(lam * founderSum 1 α e))) ∂arrivalLaw =
          ENNReal.ofReal (lam ^ (α - 1) * Real.exp (-(Real.Gamma (1 - α) * lam ^ α))) := by
      intro lam hlam
      have hlam0 : 0 < lam := hlam
      simp_rw [ENNReal.ofReal_mul (Real.rpow_nonneg hlam0.le _)]
      rw [lintegral_const_mul'' _ (f := fun e =>
          ENNReal.ofReal (Real.exp (-(lam * founderSum 1 α e))))
        (Real.measurable_exp.comp
          (measurable_const.mul (measurable_founderSum 1 α)).neg).ennreal_ofReal.aemeasurable,
        ← ofReal_integral_eq_lintegral_ofReal]
      · rw [integral_exp_neg_founderSum hα₀ hα₁ one_pos hlam0.le, one_mul,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hlam0.le _)]
      · refine Integrable.of_bound (Real.measurable_exp.comp
          (measurable_const.mul (measurable_founderSum 1 α)).neg).aestronglyMeasurable 1
          (by
            filter_upwards [ae_arrivalLaw_pos] with e hpos
            have hnn : 0 ≤ founderSum 1 α e := tsum_nonneg fun j => by
              unfold founderPoint
              exact Real.rpow_nonneg (div_nonneg (Finset.sum_nonneg fun k _ => (hpos k).le)
                zero_le_one) _
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hlam0.le hnn)))
      · exact ae_of_all _ fun _ => (Real.exp_pos _).le
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner_e]
    -- Evaluate `∫_0^∞ lam^(α - 1) * exp (-Γ(1 - α) * lam^α) dlam = 1 / (α * Γ(1 - α))`
    have hgam1 : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
    have hval : ∫⁻ lam in Ioi (0 : ℝ),
        ENNReal.ofReal (lam ^ (α - 1) * Real.exp (-(Real.Gamma (1 - α) * lam ^ α))) =
        ENNReal.ofReal (1 / (α * Real.Gamma (1 - α))) := by
      let ψ : ℝ → ℝ := fun lam => Real.Gamma (1 - α) * lam ^ α
      have hderiv : ∀ lam ∈ Ioi (0 : ℝ),
          HasDerivWithinAt ψ (α * Real.Gamma (1 - α) * lam ^ (α - 1)) (Ioi 0) lam := by
        intro lam hlam
        have h := (hasDerivAt_rpow_const (p := α) (Or.inl (mem_Ioi.mp hlam).ne')).const_mul
          (Real.Gamma (1 - α))
        exact (h.congr_deriv (by ring)).hasDerivWithinAt
      have hinj : Set.InjOn ψ (Ioi 0) := by
        intro x hx y hy h
        have h1 : x ^ α = y ^ α := mul_left_cancel₀ hgam1.ne' h
        have := congrArg (fun t => t ^ α⁻¹) h1
        rwa [← Real.rpow_mul (mem_Ioi.mp hx).le, ← Real.rpow_mul (mem_Ioi.mp hy).le,
          mul_inv_cancel₀ hα₀.ne', Real.rpow_one, Real.rpow_one] at this
      have hrange : ψ '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
        ext u
        simp only [mem_image, mem_Ioi, ψ]
        constructor
        · rintro ⟨x, hx, rfl⟩; positivity
        · intro hu
          refine ⟨(u / Real.Gamma (1 - α)) ^ α⁻¹, by positivity, ?_⟩
          rw [← Real.rpow_mul (div_pos hu hgam1).le, inv_mul_cancel₀ hα₀.ne', Real.rpow_one,
            mul_div_cancel₀ _ hgam1.ne']
      have hsub := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj
        (fun u => ENNReal.ofReal (Real.exp (-u)))
      rw [hrange] at hsub
      have hLHS_exp : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u)) = 1 := by
        have hint_neg : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Ioi (0 : ℝ)) :=
          (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).congr_fun
            (fun u _ => by simp) measurableSet_Ioi
        rw [← ofReal_integral_eq_lintegral_ofReal hint_neg
          (ae_of_all _ fun u => (Real.exp_pos _).le)]
        have h := integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
        simp only [neg_one_mul, mul_zero, Real.exp_zero] at h
        rw [h, show (-1 : ℝ) / -1 = 1 by norm_num, ENNReal.ofReal_one]
      rw [hLHS_exp] at hsub
      have hpt : ∀ lam ∈ Ioi (0 : ℝ),
          ENNReal.ofReal |α * Real.Gamma (1 - α) * lam ^ (α - 1)| *
            ENNReal.ofReal (Real.exp (-ψ lam)) =
          ENNReal.ofReal (α * Real.Gamma (1 - α)) *
            ENNReal.ofReal (lam ^ (α - 1) * Real.exp (-(Real.Gamma (1 - α) * lam ^ α))) := by
        intro lam hlam
        have hlam0 : 0 < lam := hlam
        rw [abs_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; dsimp only [ψ]; ring
      rw [setLIntegral_congr_fun measurableSet_Ioi hpt,
        lintegral_const_mul'' _ (f := fun x : ℝ =>
          ENNReal.ofReal (x ^ (α - 1) * Real.exp (-(Real.Gamma (1 - α) * x ^ α))))
          (((measurable_id.pow_const _).mul
            (Real.measurable_exp.comp
              ((measurable_id.pow_const _).const_mul _).neg)).ennreal_ofReal).aemeasurable]
        at hsub
      have hne0 : ENNReal.ofReal (α * Real.Gamma (1 - α)) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      have hnetop : ENNReal.ofReal (α * Real.Gamma (1 - α)) ≠ ⊤ := ENNReal.ofReal_ne_top
      have hmul := congrArg (fun x => (ENNReal.ofReal (α * Real.Gamma (1 - α)))⁻¹ * x) hsub.symm
      rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 hnetop, one_mul, mul_one,
        ← ENNReal.ofReal_inv_of_pos (by positivity), ← one_div] at hmul
      exact hmul
    rw [hval, ← ENNReal.ofReal_mul (inv_nonneg.2 (Real.Gamma_pos_of_pos hα₀).le)]
    congr 1
    have hsin_ne : Real.sin (π * α) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])).ne'
    have hgam_ne : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα₀).ne'
    have hgam1_ne : Real.Gamma (1 - α) ≠ 0 := hgam1.ne'
    calc (Real.Gamma α)⁻¹ * (1 / (α * Real.Gamma (1 - α)))
        = (α * (Real.Gamma α * Real.Gamma (1 - α)))⁻¹ := by field_simp [hgam_ne, hgam1_ne, hα₀.ne']
      _ = (α * (π / Real.sin (π * α)))⁻¹ := by rw [Real.Gamma_mul_Gamma_one_sub]
      _ = Real.sin (π * α) / (π * α) := by field_simp [hsin_ne, pi_pos.ne', hα₀.ne']
  rw [hmoment, ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hc_pos _).le]
  congr 1
  unfold founderSFS
  dsimp only [c]
  ring

/-! ### Section 4: Weak convergence of the scaled type-1 population (`tendsto_typeOneSize`) -/

private lemma tendsto_integral_of_tendsto_laplace {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₁]
    {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₂]
    {X : ℝ → Ω₁ → ℝ} {V : Ω₂ → ℝ}
    (hX_meas : ∀ t, Measurable (X t)) (hV_meas : Measurable V)
    (hX_nn : ∀ t, ∀ᵐ p ∂μ₁, 0 ≤ X t p) (hV_nn : ∀ᵐ e ∂μ₂, 0 ≤ V e)
    (hlap : ∀ θ : ℝ, 0 ≤ θ →
      Tendsto (fun t => ∫ p, Real.exp (-(θ * X t p)) ∂μ₁) atTop
        (𝓝 (∫ e, Real.exp (-(θ * V e)) ∂μ₂)))
    (g : ℝ →ᵇ ℝ) :
    Tendsto (fun t => ∫ p, g (X t p) ∂μ₁) atTop (𝓝 (∫ e, g (V e) ∂μ₂)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let B : ℝ := ‖g‖ + 1
  have hB_pos : 0 < B := by positivity
  have hg_le : ∀ x : ℝ, |g x| ≤ B := fun x => by
    have h1 : |g x| ≤ ‖g‖ := by
      simpa [Real.norm_eq_abs] using g.norm_coe_le_norm x
    linarith
  -- Step 1: Tightness via Laplace transform near θ = 0
  have hlap0 : Tendsto (fun n : ℕ =>
      ∫ e, Real.exp (-((1 / ((n : ℝ) + 1)) * V e)) ∂μ₂) atTop (𝓝 1) := by
    have h1 : ∫ _, (1 : ℝ) ∂μ₂ = 1 := by simp
    have hlim : Tendsto (fun n : ℕ =>
        ∫ e, Real.exp (-((1 / ((n : ℝ) + 1)) * V e)) ∂μ₂) atTop (𝓝 (∫ _, (1 : ℝ) ∂μ₂)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_
        (integrable_const 1) ?_ ?_
      · intro n
        exact (Real.measurable_exp.comp
          ((measurable_const.mul hV_meas).neg)).aestronglyMeasurable
      · intro n
        filter_upwards [hV_nn] with e he
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (by positivity) he))
      · filter_upwards [hV_nn] with e _
        have h0 : Tendsto (fun n : ℕ => -((1 / ((n : ℝ) + 1)) * V e)) atTop (𝓝 0) := by
          have := (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (V e)).neg
          simpa using this
        have h := (Real.continuous_exp.tendsto 0).comp h0
        rw [Real.exp_zero] at h
        exact h
    rwa [h1] at hlim
  have hev0 : ∀ᶠ n : ℕ in atTop,
      |∫ e, Real.exp (-((1 / ((n : ℝ) + 1)) * V e)) ∂μ₂ - 1| < ε / (24 * B) := by
    rw [Metric.tendsto_atTop] at hlap0
    obtain ⟨N, hN⟩ := hlap0 (ε / (24 * B)) (by positivity)
    exact eventually_atTop.2 ⟨N, fun n hn => by simpa [Real.dist_eq] using hN n hn⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev0
  let θ₀ : ℝ := 1 / ((N₀ : ℝ) + 1)
  have hθ₀_pos : 0 < θ₀ := by positivity
  have hV_tight : 1 - ∫ e, Real.exp (-(θ₀ * V e)) ∂μ₂ < ε / (24 * B) := by
    have h := hN₀ N₀ le_rfl
    rw [abs_lt] at h
    linarith
  have hlap_θ₀ := hlap θ₀ hθ₀_pos.le
  rw [Metric.tendsto_atTop] at hlap_θ₀
  obtain ⟨T₁, hT₁⟩ := hlap_θ₀ (ε / (24 * B)) (by positivity)
  have hX_tight : ∀ t ≥ T₁, 1 - ∫ p, Real.exp (-(θ₀ * X t p)) ∂μ₁ < ε / (12 * B) := by
    intro t ht
    have h := hT₁ t ht
    rw [Real.dist_eq, abs_lt] at h
    have hsum : ε / (24 * B) + ε / (24 * B) = ε / (12 * B) := by
      field_simp [hB_pos.ne']; ring
    linarith
  let M : ℝ := Real.log 2 / θ₀
  have hM_pos : 0 < M := div_pos (Real.log_pos (by norm_num)) hθ₀_pos
  have htrunc_pt : ∀ x : ℝ, 0 ≤ x →
      |g x - g (min x M)| ≤ 4 * B * (1 - Real.exp (-(θ₀ * x))) := by
    intro x hx
    by_cases hle : x ≤ M
    · rw [min_eq_left hle, sub_self, abs_zero]
      have h1 : Real.exp (-(θ₀ * x)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      nlinarith
    · push Not at hle
      have hmin : min x M = M := min_eq_right hle.le
      rw [hmin]
      have hexp_le : Real.exp (-(θ₀ * x)) ≤ 1 / 2 := by
        calc Real.exp (-(θ₀ * x)) ≤ Real.exp (-(θ₀ * M)) :=
              Real.exp_le_exp.2 (by nlinarith)
          _ = Real.exp (-Real.log 2) := by
              congr 1; dsimp only [M]; field_simp [hθ₀_pos.ne']
          _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
      have hdiff : |g x - g M| ≤ 2 * B := by
        calc |g x - g M| ≤ |g x| + |g M| := abs_sub _ _
          _ ≤ B + B := add_le_add (hg_le x) (hg_le M)
          _ = 2 * B := by ring
      nlinarith
  have hg_int_X : ∀ t, Integrable (fun p => g (X t p)) μ₁ := fun t =>
    Integrable.of_bound (g.continuous.measurable.comp (hX_meas t)).aestronglyMeasurable B
      (ae_of_all _ fun p => by simpa [Real.norm_eq_abs] using hg_le (X t p))
  have hg_int_V : Integrable (fun e => g (V e)) μ₂ :=
    Integrable.of_bound (g.continuous.measurable.comp hV_meas).aestronglyMeasurable B
      (ae_of_all _ fun e => by simpa [Real.norm_eq_abs] using hg_le (V e))
  have hmin_meas_X : ∀ t, Measurable (fun p => g (min (X t p) M)) := fun t =>
    g.continuous.measurable.comp ((hX_meas t).min measurable_const)
  have hmin_meas_V : Measurable (fun e => g (min (V e) M)) :=
    g.continuous.measurable.comp (hV_meas.min measurable_const)
  have hmin_int_X : ∀ t, Integrable (fun p => g (min (X t p) M)) μ₁ := fun t =>
    Integrable.of_bound (hmin_meas_X t).aestronglyMeasurable B
      (ae_of_all _ fun p => by simpa [Real.norm_eq_abs] using hg_le _)
  have hmin_int_V : Integrable (fun e => g (min (V e) M)) μ₂ :=
    Integrable.of_bound hmin_meas_V.aestronglyMeasurable B
      (ae_of_all _ fun e => by simpa [Real.norm_eq_abs] using hg_le _)
  have hexp_int_X : ∀ (t : ℝ) (θ : ℝ), 0 ≤ θ →
      Integrable (fun p => Real.exp (-(θ * X t p))) μ₁ := fun t θ hθ =>
    Integrable.of_bound (Real.measurable_exp.comp
      ((measurable_const.mul (hX_meas t)).neg)).aestronglyMeasurable 1
      (by
        filter_upwards [hX_nn t] with p hp
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.2 (by nlinarith))
  have hexp_int_V : ∀ θ : ℝ, 0 ≤ θ →
      Integrable (fun e => Real.exp (-(θ * V e))) μ₂ := fun θ hθ =>
    Integrable.of_bound (Real.measurable_exp.comp
      ((measurable_const.mul hV_meas).neg)).aestronglyMeasurable 1
      (by
        filter_upwards [hV_nn] with e he
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.2 (by nlinarith))
  have htrunc_V : |∫ e, g (V e) ∂μ₂ - ∫ e, g (min (V e) M) ∂μ₂| < ε / 6 := by
    rw [← integral_sub hg_int_V hmin_int_V]
    calc |∫ e, (g (V e) - g (min (V e) M)) ∂μ₂|
        ≤ ∫ e, |g (V e) - g (min (V e) M)| ∂μ₂ := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun e => g (V e) - g (min (V e) M))
      _ ≤ ∫ e, 4 * B * (1 - Real.exp (-(θ₀ * V e))) ∂μ₂ := by
          refine integral_mono_ae (hg_int_V.sub hmin_int_V).abs
            (((integrable_const 1).sub (hexp_int_V θ₀ hθ₀_pos.le)).const_mul (4 * B)) ?_
          filter_upwards [hV_nn] with e he
          exact htrunc_pt (V e) he
      _ = 4 * B * (1 - ∫ e, Real.exp (-(θ₀ * V e)) ∂μ₂) := by
          rw [integral_const_mul, integral_sub (integrable_const 1) (hexp_int_V θ₀ hθ₀_pos.le),
            integral_const, probReal_univ, one_smul]
      _ < 4 * B * (ε / (24 * B)) := mul_lt_mul_of_pos_left hV_tight (by positivity)
      _ = ε / 6 := by field_simp [hB_pos.ne']; ring
  have htrunc_X : ∀ t ≥ T₁, |∫ p, g (X t p) ∂μ₁ - ∫ p, g (min (X t p) M) ∂μ₁| < ε / 3 := by
    intro t ht
    rw [← integral_sub (hg_int_X t) (hmin_int_X t)]
    calc |∫ p, (g (X t p) - g (min (X t p) M)) ∂μ₁|
        ≤ ∫ p, |g (X t p) - g (min (X t p) M)| ∂μ₁ := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun p => g (X t p) - g (min (X t p) M))
      _ ≤ ∫ p, 4 * B * (1 - Real.exp (-(θ₀ * X t p))) ∂μ₁ := by
          refine integral_mono_ae ((hg_int_X t).sub (hmin_int_X t)).abs
            (((integrable_const 1).sub (hexp_int_X t θ₀ hθ₀_pos.le)).const_mul (4 * B)) ?_
          filter_upwards [hX_nn t] with p hp
          exact htrunc_pt (X t p) hp
      _ = 4 * B * (1 - ∫ p, Real.exp (-(θ₀ * X t p)) ∂μ₁) := by
          rw [integral_const_mul,
            integral_sub (integrable_const 1) (hexp_int_X t θ₀ hθ₀_pos.le),
            integral_const, probReal_univ, one_smul]
      _ < 4 * B * (ε / (12 * B)) := mul_lt_mul_of_pos_left (hX_tight t ht) (by positivity)
      _ = ε / 3 := by field_simp [hB_pos.ne']; ring
  -- Step 2: Weierstrass approximation of `u ↦ g (min (-log u) M)` on `[0, 1]`
  let h : ℝ → ℝ := fun u => if u ≤ 0 then g M else g (min (-Real.log u) M)
  have hh_cont : ContinuousOn h (Icc 0 1) := by
    intro u hu
    by_cases hu0 : u = 0
    · subst hu0
      have hconst : h =ᶠ[𝓝 (0 : ℝ)] fun _ => g M := by
        filter_upwards [Iio_mem_nhds (Real.exp_pos (-M))] with v hv
        dsimp only [h]
        by_cases hv0 : v ≤ 0
        · simp [hv0]
        · push Not at hv0
          have hlog : M < -Real.log v := by
            have h1 : Real.log v < -M := by
              rw [← Real.log_exp (-M)]
              exact Real.log_lt_log hv0 hv
            linarith
          simp [not_le.2 hv0, min_eq_right hlog.le]
      exact (continuousAt_const.congr hconst.symm).continuousWithinAt
    · have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
      have hloc : h =ᶠ[𝓝 u] fun v => g (min (-Real.log v) M) := by
        filter_upwards [Ioi_mem_nhds hu_pos] with v hv
        simp [h, not_le.2 hv]
      have hc : ContinuousAt (fun v : ℝ => g (min (-Real.log v) M)) u :=
        g.continuous.continuousAt.comp
          (((Real.continuousAt_log hu_pos.ne').neg).min continuousAt_const)
      exact (hc.congr hloc.symm).continuousWithinAt
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn 0 1 h hh_cont (ε / 6) (by positivity)
  have hP_pt : ∀ x : ℝ, 0 ≤ x → |P.eval (Real.exp (-x)) - g (min x M)| < ε / 6 := by
    intro x hx
    have hmem : Real.exp (-x) ∈ Icc (0 : ℝ) 1 :=
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩
    have hh_eq : h (Real.exp (-x)) = g (min x M) := by
      simp [h, not_le.2 (Real.exp_pos (-x)), Real.log_exp]
    rw [← hh_eq]
    exact hP (Real.exp (-x)) hmem
  have hP_eval : ∀ x : ℝ, P.eval (Real.exp (-x)) =
      ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * Real.exp (-((k : ℝ) * x)) := by
    intro x
    rw [Polynomial.eval_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Real.exp_nat_mul]
    congr 2; ring
  have hP_int_X' : ∀ t, Integrable (fun p => P.eval (Real.exp (-X t p))) μ₁ := fun t => by
    simp_rw [hP_eval]
    refine Finset.induction_on (Finset.range (P.natDegree + 1)) ?_ ?_
    · simp
    · intro k s hk ih
      simp_rw [Finset.sum_insert hk]
      exact ((hexp_int_X t (k : ℝ) (Nat.cast_nonneg k)).const_mul _).add ih
  have hP_int_V' : Integrable (fun e => P.eval (Real.exp (-V e))) μ₂ := by
    simp_rw [hP_eval]
    refine Finset.induction_on (Finset.range (P.natDegree + 1)) ?_ ?_
    · simp
    · intro k s hk ih
      simp_rw [Finset.sum_insert hk]
      exact ((hexp_int_V (k : ℝ) (Nat.cast_nonneg k)).const_mul _).add ih
  have hP_int_X : ∀ t, ∫ p, P.eval (Real.exp (-X t p)) ∂μ₁ =
      ∑ k ∈ Finset.range (P.natDegree + 1),
        P.coeff k * ∫ p, Real.exp (-((k : ℝ) * X t p)) ∂μ₁ := by
    intro t
    simp_rw [hP_eval]
    refine Finset.induction_on (Finset.range (P.natDegree + 1)) ?_ ?_
    · simp
    · intro k s hk ih
      simp_rw [Finset.sum_insert hk]
      have hs_int : Integrable (fun p => ∑ j ∈ s, P.coeff j *
          Real.exp (-((j : ℝ) * X t p))) μ₁ := by
        refine Finset.induction_on s (by simp) fun j s' hj ih' => ?_
        simp_rw [Finset.sum_insert hj]
        exact ((hexp_int_X t (j : ℝ) (Nat.cast_nonneg j)).const_mul _).add ih'
      rw [integral_add ((hexp_int_X t (k : ℝ) (Nat.cast_nonneg k)).const_mul _) hs_int,
        integral_const_mul, ih]
  have hP_int_V : ∫ e, P.eval (Real.exp (-V e)) ∂μ₂ =
      ∑ k ∈ Finset.range (P.natDegree + 1),
        P.coeff k * ∫ e, Real.exp (-((k : ℝ) * V e)) ∂μ₂ := by
    simp_rw [hP_eval]
    refine Finset.induction_on (Finset.range (P.natDegree + 1)) ?_ ?_
    · simp
    · intro k s hk ih
      simp_rw [Finset.sum_insert hk]
      have hs_int : Integrable (fun e => ∑ j ∈ s, P.coeff j *
          Real.exp (-((j : ℝ) * V e))) μ₂ := by
        refine Finset.induction_on s (by simp) fun j s' hj ih' => ?_
        simp_rw [Finset.sum_insert hj]
        exact ((hexp_int_V (j : ℝ) (Nat.cast_nonneg j)).const_mul _).add ih'
      rw [integral_add ((hexp_int_V (k : ℝ) (Nat.cast_nonneg k)).const_mul _) hs_int,
        integral_const_mul, ih]
  have hP_tendsto : Tendsto (fun t => ∫ p, P.eval (Real.exp (-X t p)) ∂μ₁) atTop
      (𝓝 (∫ e, P.eval (Real.exp (-V e)) ∂μ₂)) := by
    simp_rw [hP_int_X, hP_int_V]
    refine Finset.induction_on (Finset.range (P.natDegree + 1)) ?_ ?_
    · simp
    · intro k s hk ih
      simp_rw [Finset.sum_insert hk]
      exact ((hlap (k : ℝ) (Nat.cast_nonneg k)).const_mul (P.coeff k)).add ih
  rw [Metric.tendsto_atTop] at hP_tendsto
  obtain ⟨T₂, hT₂⟩ := hP_tendsto (ε / 6) (by positivity)
  refine ⟨max T₁ T₂, fun t ht => ?_⟩
  rw [Real.dist_eq]
  have h1 := htrunc_X t (le_trans (le_max_left _ _) ht)
  have h2 : |∫ p, g (min (X t p) M) ∂μ₁ - ∫ p, P.eval (Real.exp (-X t p)) ∂μ₁| ≤ ε / 6 := by
    rw [← integral_sub (hmin_int_X t) (hP_int_X' t)]
    calc |∫ p, (g (min (X t p) M) - P.eval (Real.exp (-X t p))) ∂μ₁|
        ≤ ∫ p, |g (min (X t p) M) - P.eval (Real.exp (-X t p))| ∂μ₁ := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm
              (fun p => g (min (X t p) M) - P.eval (Real.exp (-X t p)))
      _ ≤ ∫ _, (ε / 6) ∂μ₁ := by
          refine integral_mono_ae ((hmin_int_X t).sub (hP_int_X' t)).abs (integrable_const _) ?_
          filter_upwards [hX_nn t] with p hp
          rw [abs_sub_comm]
          exact (hP_pt (X t p) hp).le
      _ = ε / 6 := by simp
  have h3 : |∫ p, P.eval (Real.exp (-X t p)) ∂μ₁ - ∫ e, P.eval (Real.exp (-V e)) ∂μ₂| < ε / 6 := by
    simpa [Real.dist_eq] using hT₂ t (le_trans (le_max_right _ _) ht)
  have h4 : |∫ e, P.eval (Real.exp (-V e)) ∂μ₂ - ∫ e, g (min (V e) M) ∂μ₂| ≤ ε / 6 := by
    rw [← integral_sub hP_int_V' hmin_int_V]
    calc |∫ e, (P.eval (Real.exp (-V e)) - g (min (V e) M)) ∂μ₂|
        ≤ ∫ e, |P.eval (Real.exp (-V e)) - g (min (V e) M)| ∂μ₂ := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm
              (fun e => P.eval (Real.exp (-V e)) - g (min (V e) M))
      _ ≤ ∫ _, (ε / 6) ∂μ₂ := by
          refine integral_mono_ae (hP_int_V'.sub hmin_int_V).abs (integrable_const _) ?_
          filter_upwards [hV_nn] with e he
          exact (hP_pt (V e) he).le
      _ = ε / 6 := by simp
  have hsplit : ∫ p, g (X t p) ∂μ₁ - ∫ e, g (V e) ∂μ₂ =
      (∫ p, g (X t p) ∂μ₁ - ∫ p, g (min (X t p) M) ∂μ₁) +
      (∫ p, g (min (X t p) M) ∂μ₁ - ∫ p, P.eval (Real.exp (-X t p)) ∂μ₁) +
      (∫ p, P.eval (Real.exp (-X t p)) ∂μ₁ - ∫ e, P.eval (Real.exp (-V e)) ∂μ₂) +
      (∫ e, P.eval (Real.exp (-V e)) ∂μ₂ - ∫ e, g (min (V e) M) ∂μ₂) +
      (∫ e, g (min (V e) M) ∂μ₂ - ∫ e, g (V e) ∂μ₂) := by ring
  rw [hsplit]
  have h5 : |∫ e, g (min (V e) M) ∂μ₂ - ∫ e, g (V e) ∂μ₂| < ε / 6 := by
    rwa [abs_sub_comm]
  calc |(∫ p, g (X t p) ∂μ₁ - ∫ p, g (min (X t p) M) ∂μ₁) +
        (∫ p, g (min (X t p) M) ∂μ₁ - ∫ p, P.eval (Real.exp (-X t p)) ∂μ₁) +
        (∫ p, P.eval (Real.exp (-X t p)) ∂μ₁ - ∫ e, P.eval (Real.exp (-V e)) ∂μ₂) +
        (∫ e, P.eval (Real.exp (-V e)) ∂μ₂ - ∫ e, g (min (V e) M) ∂μ₂) +
        (∫ e, g (min (V e) M) ∂μ₂ - ∫ e, g (V e) ∂μ₂)|
      ≤ |∫ p, g (X t p) ∂μ₁ - ∫ p, g (min (X t p) M) ∂μ₁| +
        |∫ p, g (min (X t p) M) ∂μ₁ - ∫ p, P.eval (Real.exp (-X t p)) ∂μ₁| +
        |∫ p, P.eval (Real.exp (-X t p)) ∂μ₁ - ∫ e, P.eval (Real.exp (-V e)) ∂μ₂| +
        |∫ e, P.eval (Real.exp (-V e)) ∂μ₂ - ∫ e, g (min (V e) M) ∂μ₂| +
        |∫ e, g (min (V e) M) ∂μ₂ - ∫ e, g (V e) ∂μ₂| := by
        linarith [abs_add_le
          ((∫ p, g (X t p) ∂μ₁ - ∫ p, g (min (X t p) M) ∂μ₁) +
           (∫ p, g (min (X t p) M) ∂μ₁ - ∫ p, P.eval (Real.exp (-X t p)) ∂μ₁) +
           (∫ p, P.eval (Real.exp (-X t p)) ∂μ₁ - ∫ e, P.eval (Real.exp (-V e)) ∂μ₂) +
           (∫ e, P.eval (Real.exp (-V e)) ∂μ₂ - ∫ e, g (min (V e) M) ∂μ₂))
          (∫ e, g (min (V e) M) ∂μ₂ - ∫ e, g (V e) ∂μ₂),
          abs_add_le
          ((∫ p, g (X t p) ∂μ₁ - ∫ p, g (min (X t p) M) ∂μ₁) +
           (∫ p, g (min (X t p) M) ∂μ₁ - ∫ p, P.eval (Real.exp (-X t p)) ∂μ₁) +
           (∫ p, P.eval (Real.exp (-X t p)) ∂μ₁ - ∫ e, P.eval (Real.exp (-V e)) ∂μ₂))
          (∫ e, P.eval (Real.exp (-V e)) ∂μ₂ - ∫ e, g (min (V e) M) ∂μ₂),
          abs_add_le
          ((∫ p, g (X t p) ∂μ₁ - ∫ p, g (min (X t p) M) ∂μ₁) +
           (∫ p, g (min (X t p) M) ∂μ₁ - ∫ p, P.eval (Real.exp (-X t p)) ∂μ₁))
          (∫ p, P.eval (Real.exp (-X t p)) ∂μ₁ - ∫ e, P.eval (Real.exp (-V e)) ∂μ₂),
          abs_add_le
          (∫ p, g (X t p) ∂μ₁ - ∫ p, g (min (X t p) M) ∂μ₁)
          (∫ p, g (min (X t p) M) ∂μ₁ - ∫ p, P.eval (Real.exp (-X t p)) ∂μ₁)]
    _ < ε / 3 + ε / 6 + ε / 6 + ε / 6 + ε / 6 := by linarith
    _ = ε := by ring

private lemma measurable_mutationTime (l₀ u₁ V₀ : ℝ) (i : ℕ) :
    Measurable (fun e : ℕ → ℝ => mutationTime l₀ u₁ V₀ e i) := by
  unfold mutationTime
  exact measurable_const.mul (Real.measurable_log.comp
    ((measurable_const.mul (measurable_arrT (i + 1))).div_const _))

private lemma measurable_typeOneSize (l₀ l₁ u₁ V₀ t : ℝ) :
    Measurable (typeOneSize l₀ l₁ u₁ V₀ t) := by
  unfold typeOneSize
  refine Measurable.tsum fun i => ?_
  have hcond : MeasurableSet {p : (ℕ → ℝ) × (ℕ → Noise) | mutationTime l₀ u₁ V₀ p.1 i ≤ t} :=
    measurableSet_le ((measurable_mutationTime l₀ u₁ V₀ i).comp measurable_fst) measurable_const
  have hpop : Measurable fun p : (ℕ → ℝ) × (ℕ → Noise) =>
      (popSize 1 1 (1 - l₁) (t - mutationTime l₀ u₁ V₀ p.1 i) (p.2 i) : ℝ) := by
    have hm_enat : Measurable fun p : (ℕ → ℝ) × (ℕ → Noise) =>
        {c | IsAlive 1 1 (1 - l₁) (p.2 i) (t - mutationTime l₀ u₁ V₀ p.1 i) c}.encard :=
      (measurable_encard_isAlive_uncurry 1 1 (1 - l₁)).comp
        ((measurable_const.sub ((measurable_mutationTime l₀ u₁ V₀ i).comp measurable_fst)).prodMk
          ((measurable_pi_apply i).comp measurable_snd))
    exact (Measurable.of_discrete (f := fun a : ℕ∞ => (ENat.toNat a : ℝ))).comp hm_enat
  exact Measurable.ite hcond hpop measurable_const

private lemma arrT_le_iff_lt_arrCount {T : ℝ≥0} {e : ℕ → ℝ} (hpos : ∀ k, 0 < e k)
    (hlin : ∀ᶠ j : ℕ in atTop, ((j : ℝ) + 1) / 2 < arrT (j + 1) e) (i : ℕ) :
    arrT (i + 1) e ≤ (T : ℝ) ↔ i < arrCount T e := by
  constructor
  · intro hle
    have hfin : {k : ℕ | arrT (k + 1) e ≤ (T : ℝ)}.Finite := by
      obtain ⟨K, hK⟩ := eventually_atTop.1 hlin
      obtain ⟨N, hN⟩ := exists_nat_gt (2 * (T : ℝ))
      refine (Set.finite_Iio (max K N)).subset fun k hk => ?_
      by_contra hge
      simp only [mem_Iio, not_lt] at hge
      have h1 := hK k (le_trans (le_max_left _ _) hge)
      have h2 : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (le_trans (le_max_right _ _) hge)
      have hk_le : arrT (k + 1) e ≤ (T : ℝ) := hk
      linarith
    have hsub : Iic i ⊆ {k : ℕ | arrT (k + 1) e ≤ (T : ℝ)} := fun k hk => by
      have hm := PoissonProcess.arrivalTime_mono (fun m (e : ℕ → ℝ) => e m) e
        (fun m => (hpos m).le) (Nat.add_le_add_right hk 1)
      exact hm.trans hle
    have hcard := Set.ncard_le_ncard hsub hfin
    rw [show Iic i = (Finset.range (i + 1) : Set ℕ) by ext k; simp,
      Set.ncard_coe_finset, Finset.card_range] at hcard
    change i < {k : ℕ | arrT (k + 1) e ≤ (T : ℝ)}.ncard
    omega
  · intro hlt
    exact PoissonProcess.arrivalTime_le_of_lt_count (fun k => (hpos k).le) hlt

private lemma integral_exp_neg_typeOneSize {l₀ l₁ u₁ V₀ t θ : ℝ}
    (hl₀ : 0 < l₀) (hl₁0 : 0 < l₁) (hl₁1 : l₁ ≤ 1) (hu₁ : 0 < u₁) (hV₀ : 0 < V₀)
    (hθ : 0 < θ) :
    ∫ p, Real.exp (-(θ * typeOneSize l₀ l₁ u₁ V₀ t p)) ∂twoTypeLaw =
      Real.exp (-(∫ s in Iic t, u₁ * V₀ * Real.exp (l₀ * s) *
        (1 - bdPGF l₁ (t - s) (Real.exp (-θ))))) := by
  let μ_ω : Measure (ℕ → Noise) := Measure.infinitePi fun _ : ℕ => noiseLaw 0
  have : IsProbabilityMeasure μ_ω := by unfold μ_ω; infer_instance
  let T_t : ℝ≥0 := (u₁ * V₀ * Real.exp (l₀ * t) / l₀).toNNReal
  have hT_pos : 0 < u₁ * V₀ * Real.exp (l₀ * t) / l₀ := by positivity
  have hT_val : (T_t : ℝ) = u₁ * V₀ * Real.exp (l₀ * t) / l₀ :=
    Real.coe_toNNReal _ hT_pos.le
  have hmut_iff : ∀ (e : ℕ → ℝ), (∀ k, 0 < e k) → ∀ i : ℕ,
      mutationTime l₀ u₁ V₀ e i ≤ t ↔ arrT (i + 1) e ≤ (T_t : ℝ) := by
    intro e hpos i
    unfold mutationTime
    have hA_pos : 0 < PoissonProcess.arrivalTime (fun k (e : ℕ → ℝ) => e k) (i + 1) e := by
      unfold PoissonProcess.arrivalTime
      rw [Finset.sum_range_succ]
      have hnn : 0 ≤ ∑ k ∈ Finset.range i, e k := Finset.sum_nonneg fun k _ => (hpos k).le
      linarith [hpos i]
    change l₀⁻¹ * Real.log (l₀ * PoissonProcess.arrivalTime (fun k e => e k) (i + 1) e /
        (u₁ * V₀)) ≤ t ↔
      PoissonProcess.arrivalTime (fun k e => e k) (i + 1) e ≤ (T_t : ℝ)
    rw [hT_val, inv_mul_le_iff₀ hl₀, Real.log_le_iff_le_exp (by positivity),
      div_le_iff₀ (mul_pos hu₁ hV₀), le_div_iff₀ hl₀]
    constructor <;> intro h <;> nlinarith
  have htype_nn : ∀ p, 0 ≤ typeOneSize l₀ l₁ u₁ V₀ t p := fun p =>
    tsum_nonneg fun i => by split_ifs <;> positivity
  have hint_prod : Integrable (fun p : (ℕ → ℝ) × (ℕ → Noise) =>
      Real.exp (-(θ * typeOneSize l₀ l₁ u₁ V₀ t p))) twoTypeLaw :=
    Integrable.of_bound (Real.measurable_exp.comp
      ((measurable_const.mul (measurable_typeOneSize l₀ l₁ u₁ V₀ t)).neg)).aestronglyMeasurable 1
      (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.2 (by nlinarith [htype_nn p]))
  change ∫ p, Real.exp (-(θ * typeOneSize l₀ l₁ u₁ V₀ t p)) ∂(arrivalLaw.prod μ_ω) = _
  rw [integral_prod _ hint_prod]
  -- Evaluate the inner `ω`-integral for a.e. `e`
  have hinner : (fun e : ℕ → ℝ =>
      ∫ ω, Real.exp (-(θ * typeOneSize l₀ l₁ u₁ V₀ t (e, ω))) ∂μ_ω) =ᵐ[arrivalLaw]
      fun e => ∏ j : Fin (arrCount T_t e),
        bdPGF l₁ (t - mutationTime l₀ u₁ V₀ e j.1) (Real.exp (-θ)) := by
    filter_upwards [ae_arrivalLaw_pos, ae_arrivalLaw_linear_lower] with e hpos hlin
    let N := arrCount T_t e
    have hsum_fin : ∀ ω : ℕ → Noise, typeOneSize l₀ l₁ u₁ V₀ t (e, ω) =
        ∑ j : Fin N,
          (popSize 1 1 (1 - l₁) (t - mutationTime l₀ u₁ V₀ e j.1) (ω j.1) : ℝ) := by
      intro ω
      unfold typeOneSize
      rw [tsum_eq_sum (s := Finset.range N) (fun i hi => by
        have hge : ¬ i < N := by simpa [Finset.mem_range] using hi
        have hnot : ¬ mutationTime l₀ u₁ V₀ e i ≤ t := by
          rw [hmut_iff e hpos i, arrT_le_iff_lt_arrCount hpos hlin i]
          exact hge
        simp [hnot])]
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hle : mutationTime l₀ u₁ V₀ e j.1 ≤ t := by
        rw [hmut_iff e hpos j.1, arrT_le_iff_lt_arrCount hpos hlin j.1]
        exact j.2
      simp [hle]
    have hprod_exp : ∀ ω : ℕ → Noise,
        Real.exp (-(θ * typeOneSize l₀ l₁ u₁ V₀ t (e, ω))) =
        ∏ j : Fin N,
          Real.exp (-(θ * (popSize 1 1 (1 - l₁)
            (t - mutationTime l₀ u₁ V₀ e j.1) (ω j.1) : ℝ))) := by
      intro ω
      rw [hsum_fin ω, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
    simp_rw [hprod_exp]
    have hnn_fin : ∀ j : Fin N, ∀ ω : ℕ → Noise,
        0 ≤ Real.exp (-(θ * (popSize 1 1 (1 - l₁)
          (t - mutationTime l₀ u₁ V₀ e j.1) (ω j.1) : ℝ))) := fun _ _ => (Real.exp_pos _).le
    have hmeas_j : ∀ j : Fin N, Measurable fun ω : ℕ → Noise =>
        Real.exp (-(θ * (popSize 1 1 (1 - l₁)
          (t - mutationTime l₀ u₁ V₀ e j.1) (ω j.1) : ℝ))) := fun j => by
      have hm_enat : Measurable fun x : Noise =>
          {c | IsAlive 1 1 (1 - l₁) x (t - mutationTime l₀ u₁ V₀ e j.1) c}.encard :=
        (measurable_encard_isAlive_uncurry 1 1 (1 - l₁)).comp measurable_prodMk_left
      have hm_pop : Measurable fun x : Noise =>
          Real.exp (-(θ * (popSize 1 1 (1 - l₁)
            (t - mutationTime l₀ u₁ V₀ e j.1) x : ℝ))) :=
        Real.measurable_exp.comp ((measurable_const.mul
          ((Measurable.of_discrete (f := fun a : ℕ∞ => (ENat.toNat a : ℝ))).comp hm_enat)).neg)
      exact hm_pop.comp (measurable_pi_apply j.1)
    -- Convert to lintegral, use iIndepFun_infinitePi, and convert back
    have hprod_le1 : ∀ ω : ℕ → Noise,
        0 ≤ ∏ j : Fin N, Real.exp (-(θ * (popSize 1 1 (1 - l₁)
          (t - mutationTime l₀ u₁ V₀ e j.1) (ω j.1) : ℝ))) := fun ω =>
      Finset.prod_nonneg fun j _ => hnn_fin j ω
    have hbd_nn : ∀ j : Fin N,
        0 ≤ bdPGF l₁ (t - mutationTime l₀ u₁ V₀ e j.1) (Real.exp (-θ)) := fun j => by
      have hle : mutationTime l₀ u₁ V₀ e j.1 ≤ t := by
        rw [hmut_iff e hpos j.1, arrT_le_iff_lt_arrCount hpos hlin j.1]
        exact j.2
      exact (bdPGF_mem_Icc hl₁0 hl₁1 (sub_nonneg.2 hle)
        (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by linarith))).1
    have hlhs_nn : 0 ≤ ∫ ω, ∏ j : Fin N, Real.exp (-(θ * (popSize 1 1 (1 - l₁)
        (t - mutationTime l₀ u₁ V₀ e j.1) (ω j.1) : ℝ))) ∂μ_ω :=
      integral_nonneg hprod_le1
    have hrhs_nn : 0 ≤ ∏ j : Fin N,
        bdPGF l₁ (t - mutationTime l₀ u₁ V₀ e j.1) (Real.exp (-θ)) :=
      Finset.prod_nonneg fun j _ => hbd_nn j
    rw [← ENNReal.ofReal_eq_ofReal_iff hlhs_nn hrhs_nn, ofReal_integral_eq_lintegral_ofReal]
    · simp_rw [ENNReal.ofReal_prod_of_nonneg (fun j _ => hnn_fin j _)]
      have hind_nat : iIndepFun (fun (k : ℕ) (ω : ℕ → Noise) => ω k) μ_ω :=
        iIndepFun_infinitePi (P := fun _ : ℕ => noiseLaw 0) (X := fun _ x => x)
          (fun _ => measurable_id)
      have hind_fin : iIndepFun (fun (j : Fin N) (ω : ℕ → Noise) =>
          ENNReal.ofReal (Real.exp (-(θ * (popSize 1 1 (1 - l₁)
            (t - mutationTime l₀ u₁ V₀ e j.1) (ω j.1) : ℝ))))) μ_ω := by
        have h1 : iIndepFun (fun (j : Fin N) (ω : ℕ → Noise) => ω j.1) μ_ω :=
          hind_nat.precomp Fin.val_injective
        refine h1.comp (fun j x => ENNReal.ofReal (Real.exp (-(θ * (popSize 1 1 (1 - l₁)
          (t - mutationTime l₀ u₁ V₀ e j.1) x : ℝ))))) fun j => ?_
        have hm_enat : Measurable fun x : Noise =>
            {c | IsAlive 1 1 (1 - l₁) x (t - mutationTime l₀ u₁ V₀ e j.1) c}.encard :=
          (measurable_encard_isAlive_uncurry 1 1 (1 - l₁)).comp measurable_prodMk_left
        exact (Real.measurable_exp.comp ((measurable_const.mul
          ((Measurable.of_discrete (f := fun a : ℕ∞ => (ENat.toNat a : ℝ))).comp
            hm_enat)).neg)).ennreal_ofReal
      rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind_fin
        (fun j => (hmeas_j j).ennreal_ofReal),
        ENNReal.ofReal_prod_of_nonneg (fun j _ => hbd_nn j)]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hmap_j : μ_ω.map (fun ω : ℕ → Noise => ω j.1) = noiseLaw 0 :=
        Measure.infinitePi_map_eval (fun _ : ℕ => noiseLaw 0) j.1
      have hm_x : Measurable fun x : Noise => ENNReal.ofReal (Real.exp (-(θ *
          (popSize 1 1 (1 - l₁) (t - mutationTime l₀ u₁ V₀ e j.1) x : ℝ)))) := by
        have hm_enat : Measurable fun x : Noise =>
            {c | IsAlive 1 1 (1 - l₁) x (t - mutationTime l₀ u₁ V₀ e j.1) c}.encard :=
          (measurable_encard_isAlive_uncurry 1 1 (1 - l₁)).comp measurable_prodMk_left
        exact (Real.measurable_exp.comp ((measurable_const.mul
          ((Measurable.of_discrete (f := fun a : ℕ∞ => (ENat.toNat a : ℝ))).comp
            hm_enat)).neg)).ennreal_ofReal
      have hch : ∫⁻ ω, ENNReal.ofReal (Real.exp (-(θ * (popSize 1 1 (1 - l₁)
          (t - mutationTime l₀ u₁ V₀ e j.1) (ω j.1) : ℝ)))) ∂μ_ω =
          ∫⁻ x, ENNReal.ofReal (Real.exp (-(θ * (popSize 1 1 (1 - l₁)
            (t - mutationTime l₀ u₁ V₀ e j.1) x : ℝ)))) ∂(noiseLaw 0) := by
        rw [← hmap_j, lintegral_map hm_x (measurable_pi_apply j.1)]
      rw [hch, ← ofReal_integral_eq_lintegral_ofReal]
      · have hle : mutationTime l₀ u₁ V₀ e j.1 ≤ t := by
          rw [hmut_iff e hpos j.1, arrT_le_iff_lt_arrCount hpos hlin j.1]
          exact j.2
        rw [integral_exp_neg_popSize hl₁0 hl₁1 (sub_nonneg.2 hle) hθ.le]
      · have hm_enat : Measurable fun x : Noise =>
            {c | IsAlive 1 1 (1 - l₁) x (t - mutationTime l₀ u₁ V₀ e j.1) c}.encard :=
          (measurable_encard_isAlive_uncurry 1 1 (1 - l₁)).comp measurable_prodMk_left
        exact Integrable.of_bound (Real.measurable_exp.comp ((measurable_const.mul
          ((Measurable.of_discrete (f := fun a : ℕ∞ => (ENat.toNat a : ℝ))).comp
            hm_enat)).neg)).aestronglyMeasurable 1
          (ae_of_all _ fun x => by
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
      · exact ae_of_all _ fun x => (Real.exp_pos _).le
    · refine Integrable.of_bound
        (Finset.measurable_prod _ fun j _ => hmeas_j j).aestronglyMeasurable 1
        (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hprod_le1 ω)]
          refine Finset.induction_on (Finset.univ : Finset (Fin N)) (by simp) fun j s hj ih => ?_
          rw [Finset.prod_insert hj]
          have h1 : Real.exp (-(θ * (popSize 1 1 (1 - l₁)
              (t - mutationTime l₀ u₁ V₀ e j.1) (ω j.1) : ℝ))) ≤ 1 :=
            Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
          have h2 : 0 ≤ ∏ k ∈ s, Real.exp (-(θ * (popSize 1 1 (1 - l₁)
              (t - mutationTime l₀ u₁ V₀ e k.1) (ω k.1) : ℝ))) :=
            Finset.prod_nonneg fun k _ => hnn_fin k ω
          nlinarith)
    · exact ae_of_all _ hprod_le1
  rw [integral_congr_ae hinner]
  -- Now apply Campbell's exponential formula `lintegral_prod_arrivalTime_exp`
  let G : ℝ → ℝ := fun y =>
    if y ≤ 0 then 1 - l₁
    else bdPGF l₁ (max 0 (t - l₀⁻¹ * Real.log (l₀ * y / (u₁ * V₀)))) (Real.exp (-θ))
  have hz_lt1 : Real.exp (-θ) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h1mz_pos : 0 < 1 - Real.exp (-θ) := sub_pos.2 hz_lt1
  have hG_nn : ∀ y : ℝ, 0 ≤ G y := fun y => by
    dsimp only [G]
    split_ifs
    · linarith
    · exact (bdPGF_mem_Icc hl₁0 hl₁1 (le_max_left _ _) (Real.exp_pos _).le hz_lt1.le).1
  have hG_le1 : ∀ y : ℝ, G y ≤ 1 := fun y => by
    dsimp only [G]
    split_ifs
    · linarith
    · exact (bdPGF_mem_Icc hl₁0 hl₁1 (le_max_left _ _) (Real.exp_pos _).le hz_lt1.le).2
  have hG_cont : Continuous G := by
    rw [continuous_iff_continuousAt]
    intro y
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · have hloc : G =ᶠ[𝓝 y] fun _ => 1 - l₁ := by
        filter_upwards [Iio_mem_nhds hy] with u hu
        simp [G, hu.le]
      exact continuousAt_const.congr hloc.symm
    · rw [ContinuousAt, show G 0 = 1 - l₁ by simp [G]]
      rw [Metric.tendsto_nhds_nhds]
      intro ε hε
      -- As u → 0⁺, exp (-l₁ * (t - s(u))) → 0, so bdPGF → 1 - l₁
      have htau : Tendsto (fun u : ℝ =>
          Real.exp (-(l₁ * (t - l₀⁻¹ * Real.log (l₀ * u / (u₁ * V₀))))))
          (𝓝[>] 0) (𝓝 0) := by
        have hlin : Tendsto (fun u : ℝ => l₀ * u / (u₁ * V₀)) (𝓝[>] 0) (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have : Tendsto (fun u : ℝ => l₀ * u / (u₁ * V₀)) (𝓝 0) (𝓝 0) := by
              have h : ContinuousAt (fun u : ℝ => l₀ * u / (u₁ * V₀)) 0 :=
                ((continuous_const.mul continuous_id).div_const (u₁ * V₀)).continuousAt
              simpa using h.tendsto
            exact this.mono_left nhdsWithin_le_nhds
          · exact eventually_nhdsWithin_of_forall fun u hu =>
              div_pos (mul_pos hl₀ hu) (mul_pos hu₁ hV₀)
        have hlog : Tendsto (fun u : ℝ => Real.log (l₀ * u / (u₁ * V₀)))
            (𝓝[>] 0) atBot := Real.tendsto_log_nhdsGT_zero.comp hlin
        have hmul : Tendsto (fun u : ℝ => l₀⁻¹ * Real.log (l₀ * u / (u₁ * V₀)))
            (𝓝[>] 0) atBot := hlog.const_mul_atBot (inv_pos.2 hl₀)
        have hsub : Tendsto (fun u : ℝ => t - l₀⁻¹ * Real.log (l₀ * u / (u₁ * V₀)))
            (𝓝[>] 0) atTop := by
          simpa [sub_eq_add_neg] using
            (tendsto_const_nhds (x := t)).add_atTop (tendsto_neg_atBot_atTop.comp hmul)
        have hl1_mul : Tendsto (fun u : ℝ => l₁ * (t - l₀⁻¹ * Real.log (l₀ * u / (u₁ * V₀))))
            (𝓝[>] 0) atTop := hsub.const_mul_atTop hl₁0
        exact Real.tendsto_exp_neg_atTop_nhds_zero.comp hl1_mul
      have hbd_lim : Tendsto (fun e_val : ℝ =>
          1 - l₁ * (1 - Real.exp (-θ)) /
            ((1 - Real.exp (-θ)) * (1 - e_val) + l₁ * e_val))
          (𝓝 0) (𝓝 (1 - l₁)) := by
        have hc : ContinuousAt (fun e_val : ℝ =>
            1 - l₁ * (1 - Real.exp (-θ)) /
              ((1 - Real.exp (-θ)) * (1 - e_val) + l₁ * e_val)) 0 := by
          refine continuousAt_const.sub (continuousAt_const.div ?_ ?_)
          · exact (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).add
              (continuousAt_const.mul continuousAt_id)
          · simp [h1mz_pos.ne']
        have hval0 : 1 - l₁ * (1 - Real.exp (-θ)) /
            ((1 - Real.exp (-θ)) * (1 - 0) + l₁ * 0) = 1 - l₁ := by
          field_simp [h1mz_pos.ne']; ring
        rw [← hval0]
        exact hc.tendsto
      have hright : Tendsto G (𝓝[>] 0) (𝓝 (1 - l₁)) := by
        have hcomp := hbd_lim.comp htau
        refine hcomp.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < (T_t : ℝ) by rwa [hT_val])] with u hu
        have hu1 : 0 < u := hu.1
        have hle_t : l₀⁻¹ * Real.log (l₀ * u / (u₁ * V₀)) ≤ t := by
          rw [inv_mul_le_iff₀ hl₀, Real.log_le_iff_le_exp (by positivity),
            div_le_iff₀ (mul_pos hu₁ hV₀)]
          have hu2 : u < u₁ * V₀ * Real.exp (l₀ * t) / l₀ := by rw [← hT_val]; exact hu.2
          have : l₀ * u < u₁ * V₀ * Real.exp (l₀ * t) := by
            rw [mul_comm]; exact (lt_div_iff₀ hl₀).1 hu2
          nlinarith
        dsimp only [Function.comp_apply, G, bdPGF]
        rw [ite_eq_right_iff.2 (fun h => absurd h (not_le.2 hu1)),
          max_eq_right (sub_nonneg.2 hle_t)]
        have hden : 1 - (1 - l₁) * Real.exp (-(l₁ * (t - l₀⁻¹ *
            Real.log (l₀ * u / (u₁ * V₀))))) -
            (1 - Real.exp (-(l₁ * (t - l₀⁻¹ * Real.log (l₀ * u / (u₁ * V₀)))))) *
              Real.exp (-θ) ≠ 0 :=
          (bdPGF_denom_pos hl₁0 (sub_nonneg.2 hle_t) hz_lt1.le).ne'
        have hden_eq : (1 - Real.exp (-θ)) * (1 - Real.exp (-(l₁ * (t - l₀⁻¹ *
            Real.log (l₀ * u / (u₁ * V₀)))))) +
            l₁ * Real.exp (-(l₁ * (t - l₀⁻¹ * Real.log (l₀ * u / (u₁ * V₀))))) =
            1 - (1 - l₁) * Real.exp (-(l₁ * (t - l₀⁻¹ * Real.log (l₀ * u / (u₁ * V₀))))) -
            (1 - Real.exp (-(l₁ * (t - l₀⁻¹ * Real.log (l₀ * u / (u₁ * V₀)))))) *
              Real.exp (-θ) := by ring
        rw [hden_eq]
      rw [Metric.tendsto_nhdsWithin_nhds] at hright
      obtain ⟨δ, hδ, hδ_spec⟩ := hright ε hε
      refine ⟨δ, hδ, fun u hu => ?_⟩
      by_cases hu0 : u ≤ 0
      · simp [G, hu0, hε]
      · exact hδ_spec (lt_of_not_ge hu0) hu
    · have hloc : G =ᶠ[𝓝 y] fun u =>
          bdPGF l₁ (max 0 (t - l₀⁻¹ * Real.log (l₀ * u / (u₁ * V₀)))) (Real.exp (-θ)) := by
        filter_upwards [Ioi_mem_nhds hy] with u hu
        simp [G, not_le.2 hu]
      have hc : ContinuousAt (fun u : ℝ =>
          bdPGF l₁ (max 0 (t - l₀⁻¹ * Real.log (l₀ * u / (u₁ * V₀)))) (Real.exp (-θ))) y := by
        have hτ : ContinuousAt (fun u : ℝ =>
            max 0 (t - l₀⁻¹ * Real.log (l₀ * u / (u₁ * V₀)))) y := by
          refine continuousAt_const.max (continuousAt_const.sub (continuousAt_const.mul ?_))
          exact (Real.continuousAt_log (by positivity)).comp
            ((continuousAt_const.mul continuousAt_id).div_const _)
        have hexp_τ : ContinuousAt (fun u : ℝ => Real.exp (-(l₁ *
            max 0 (t - l₀⁻¹ * Real.log (l₀ * u / (u₁ * V₀)))))) y :=
          Real.continuous_exp.continuousAt.comp ((continuousAt_const.mul hτ).neg)
        unfold bdPGF
        refine continuousAt_const.sub (continuousAt_const.div ?_
          (bdPGF_denom_pos hl₁0 (le_max_left _ _) hz_lt1.le).ne')
        exact (continuousAt_const.sub (continuousAt_const.mul hexp_τ)).sub
          ((continuousAt_const.sub hexp_τ).mul continuousAt_const)
      exact hc.congr hloc.symm
  have hprod_eq : (fun e : ℕ → ℝ => ∏ j : Fin (arrCount T_t e),
      bdPGF l₁ (t - mutationTime l₀ u₁ V₀ e j.1) (Real.exp (-θ))) =ᵐ[arrivalLaw]
      fun e => ∏ j : Fin (arrCount T_t e), G (arrT (j.1 + 1) e) := by
    filter_upwards [ae_arrivalLaw_pos, ae_arrivalLaw_linear_lower] with e hpos hlin
    refine Finset.prod_congr rfl fun j _ => ?_
    have hA_pos : 0 < arrT (j.1 + 1) e := by
      unfold arrT PoissonProcess.arrivalTime
      rw [Finset.sum_range_succ]
      have hnn : 0 ≤ ∑ k ∈ Finset.range j.1, e k := Finset.sum_nonneg fun k _ => (hpos k).le
      linarith [hpos j.1]
    have hle : mutationTime l₀ u₁ V₀ e j.1 ≤ t := by
      rw [hmut_iff e hpos j.1, arrT_le_iff_lt_arrCount hpos hlin j.1]
      exact j.2
    dsimp only [G, mutationTime, arrT] at hle ⊢
    have hnot_le : ¬ PoissonProcess.arrivalTime (fun k e => e k) (j.1 + 1) e ≤ 0 :=
      not_le.2 hA_pos
    rw [ite_eq_right_iff.2 fun h => absurd h hnot_le, max_eq_right (sub_nonneg.2 hle)]
  rw [integral_congr_ae hprod_eq]
  have hcamp := lintegral_prod_arrivalTime_exp T_t hG_cont hG_nn
  have hlhs_nn : 0 ≤ ∫ e, ∏ j : Fin (arrCount T_t e), G (arrT (j.1 + 1) e) ∂arrivalLaw :=
    integral_nonneg fun e => Finset.prod_nonneg fun j _ => hG_nn _
  rw [← ENNReal.ofReal_eq_ofReal_iff hlhs_nn (Real.exp_pos _).le,
    ofReal_integral_eq_lintegral_ofReal]
  · simp_rw [ENNReal.ofReal_prod_of_nonneg (fun j _ => hG_nn _)]
    rw [hcamp]
    congr 2
    -- Change of variables `y = u₁ * V₀ * exp (l₀ * s) / l₀` from `Iic t` to `Ioc 0 T_t`
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ (T_t : ℝ))]
    let φ : ℝ → ℝ := fun s => u₁ * V₀ * Real.exp (l₀ * s) / l₀
    have hφ_deriv : ∀ s ∈ Iic t,
        HasDerivWithinAt φ (u₁ * V₀ * Real.exp (l₀ * s)) (Iic t) s := fun s _ => by
      have h := (((hasDerivAt_id' s).const_mul l₀).exp.const_mul (u₁ * V₀)).div_const l₀
      have h' : HasDerivAt φ (u₁ * V₀ * Real.exp (l₀ * s)) s := by
        convert h using 1
        field_simp [hl₀.ne']
      exact h'.hasDerivWithinAt
    have hφ_inj : Set.InjOn φ (Iic t) := by
      intro s₁ _ s₂ _ h
      have h1 : Real.exp (l₀ * s₁) = Real.exp (l₀ * s₂) := by
        have h2 : u₁ * V₀ * Real.exp (l₀ * s₁) = u₁ * V₀ * Real.exp (l₀ * s₂) :=
          (div_left_inj₀ hl₀.ne').mp h
        exact mul_left_cancel₀ (mul_pos hu₁ hV₀).ne' h2
      exact mul_left_cancel₀ hl₀.ne' (Real.exp_injective h1)
    have hφ_img : φ '' Iic t = Ioc (0 : ℝ) (T_t : ℝ) := by
      ext y
      simp only [mem_image, mem_Iic, mem_Ioc, φ]
      constructor
      · rintro ⟨s, hs, rfl⟩
        refine ⟨by positivity, ?_⟩
        rw [hT_val]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs hl₀.le))
            (by positivity)) hl₀.le
      · rintro ⟨hy0, hyT⟩
        refine ⟨l₀⁻¹ * Real.log (l₀ * y / (u₁ * V₀)), ?_, ?_⟩
        · rw [inv_mul_le_iff₀ hl₀, Real.log_le_iff_le_exp (by positivity),
            div_le_iff₀ (mul_pos hu₁ hV₀)]
          rw [hT_val, le_div_iff₀ hl₀] at hyT
          nlinarith
        · rw [mul_inv_cancel_left₀ hl₀.ne', Real.exp_log (by positivity)]
          field_simp [hl₀.ne', hu₁.ne', hV₀.ne']
    have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Iic hφ_deriv hφ_inj
      (fun y => 1 - G y)
    rw [hφ_img] at hsub
    have hT_sub : (T_t : ℝ) - ∫ x in Ioc (0 : ℝ) (T_t : ℝ), G x =
        ∫ x in Ioc (0 : ℝ) (T_t : ℝ), (1 - G x) := by
      have hG_int : IntegrableOn G (Ioc (0 : ℝ) (T_t : ℝ)) volume :=
        (hG_cont.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
      rw [integral_sub (integrableOn_const (by simp)) hG_int, setIntegral_const,
        Real.volume_real_Ioc_of_le (by positivity), sub_zero, smul_eq_mul, mul_one]
    congr 1
    rw [hT_sub, hsub]
    refine setIntegral_congr_fun measurableSet_Iic fun s hs => ?_
    have hφ_pos : 0 < φ s := by dsimp only [φ]; positivity
    have hlog_eq : l₀⁻¹ * Real.log (l₀ * φ s / (u₁ * V₀)) = s := by
      have h1 : l₀ * φ s / (u₁ * V₀) = Real.exp (l₀ * s) := by
        dsimp only [φ]; field_simp [hl₀.ne', hu₁.ne', hV₀.ne']
      rw [h1, Real.log_exp, inv_mul_cancel_left₀ hl₀.ne']
    rw [abs_of_pos (by positivity), smul_eq_mul]
    congr 1
    dsimp only [G]
    rw [ite_eq_right_iff.2 fun h => absurd h (not_le.2 hφ_pos), hlog_eq,
      max_eq_right (sub_nonneg.2 hs)]
  · exact Integrable.of_bound (measurable_prod_arrCount T_t hG_cont.measurable).aestronglyMeasurable
      1 (ae_of_all _ fun e => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun j _ => hG_nn _)]
        refine Finset.induction_on (Finset.univ : Finset (Fin (arrCount T_t e))) (by simp)
          fun j s hj ih => ?_
        rw [Finset.prod_insert hj]
        have h1 : G (arrT (j.1 + 1) e) ≤ 1 := hG_le1 _
        have h2 : 0 ≤ ∏ k ∈ s, G (arrT (k.1 + 1) e) := Finset.prod_nonneg fun k _ => hG_nn _
        nlinarith)
  · exact ae_of_all _ fun e => Finset.prod_nonneg fun j _ => hG_nn _

private lemma tendsto_integral_exp_neg_typeOneSize {l₀ l₁ u₁ V₀ lam : ℝ}
    (hl₀ : 0 < l₀) (hl : l₀ < l₁) (hl₁ : l₁ ≤ 1) (hu₁ : 0 < u₁) (hV₀ : 0 < V₀)
    (hlam : 0 ≤ lam) :
    Tendsto (fun t => ∫ p, Real.exp (-(lam *
        (Real.exp (-(l₁ * (t - medianSuccessTime l₀ l₁ u₁))) *
          typeOneSize l₀ l₁ u₁ V₀ t p))) ∂twoTypeLaw) atTop
      (𝓝 (∫ e, Real.exp (-(lam *
        founderSum (founderTailConst l₀ l₁ * V₀) (l₀ / l₁) e)) ∂arrivalLaw)) := by
  have hl₁0 : 0 < l₁ := hl₀.trans hl
  have hα₀ : 0 < l₀ / l₁ := div_pos hl₀ hl₁0
  have hα₁ : l₀ / l₁ < 1 := (div_lt_one hl₁0).mpr hl
  have hc_pos : 0 < founderTailConst l₀ l₁ * V₀ := by
    unfold founderTailConst
    have hgam : 0 < Real.Gamma (l₀ / l₁) := Real.Gamma_pos_of_pos hα₀
    positivity
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · simp
  let s₀ : ℝ := medianSuccessTime l₀ l₁ u₁
  have hlhs_eq : ∀ t : ℝ, ∫ p, Real.exp (-(lam *
      (Real.exp (-(l₁ * (t - s₀))) * typeOneSize l₀ l₁ u₁ V₀ t p))) ∂twoTypeLaw =
      Real.exp (-(∫ s, (Iic t).indicator (fun s => u₁ * V₀ * Real.exp (l₀ * s) *
        (1 - bdPGF l₁ (t - s) (Real.exp (-(lam * Real.exp (-(l₁ * (t - s₀)))))))) s)) := by
    intro t
    have hθ : 0 < lam * Real.exp (-(l₁ * (t - s₀))) := by positivity
    have h1 := integral_exp_neg_typeOneSize (t := t) hl₀ hl₁0 hl₁ hu₁ hV₀ hθ
    have hmul : (fun p => Real.exp (-(lam *
        (Real.exp (-(l₁ * (t - s₀))) * typeOneSize l₀ l₁ u₁ V₀ t p)))) =
        fun p => Real.exp (-((lam * Real.exp (-(l₁ * (t - s₀)))) *
          typeOneSize l₀ l₁ u₁ V₀ t p)) := by
      funext p; ring_nf
    rw [hmul, h1, ← integral_indicator measurableSet_Iic]
  change Tendsto (fun t => ∫ p, Real.exp (-(lam *
      (Real.exp (-(l₁ * (t - s₀))) * typeOneSize l₀ l₁ u₁ V₀ t p))) ∂twoTypeLaw) atTop _
  simp_rw [hlhs_eq]
  rw [integral_exp_neg_founderSum hα₀ hα₁ hc_pos hlam_pos.le]
  refine Real.continuous_exp.continuousAt.tendsto.comp (Tendsto.neg ?_)
  -- Dominated convergence for the exponent integral as `t → ∞`
  let limF : ℝ → ℝ := fun s =>
    u₁ * V₀ * Real.exp (l₀ * s) *
      (l₁ * lam * Real.exp (l₁ * (s₀ - s)) / (lam * Real.exp (l₁ * (s₀ - s)) + l₁))
  let dom : ℝ → ℝ := fun s =>
    if s ≤ s₀ then u₁ * V₀ * Real.exp (l₀ * s)
    else lam * u₁ * V₀ * Real.exp (l₁ * s₀) * Real.exp ((l₀ - l₁) * s)
  have hdom_int : Integrable dom volume := by
    have hleft : IntegrableOn (fun s : ℝ => u₁ * V₀ * Real.exp (l₀ * s)) (Iic s₀) volume := by
      have h1 : IntegrableOn (fun u : ℝ => Real.exp (-l₀ * u)) (Ioi (-s₀)) volume :=
        integrableOn_exp_mul_Ioi (by linarith) (-s₀)
      have h2 : Integrable (fun u : ℝ => (Ioi (-s₀)).indicator (fun x => Real.exp (-l₀ * x)) u)
          volume := (integrable_indicator_iff measurableSet_Ioi).2 h1
      have h3 := (h2.comp_neg).const_mul (u₁ * V₀)
      refine (h3.integrableOn.congr_fun (fun s hs => ?_) measurableSet_Iio).congr_set_ae
        Iio_ae_eq_Iic.symm
      have hs' : -s₀ < -s := neg_lt_neg hs
      simp only [mem_Ioi, hs', Set.indicator_of_mem, neg_mul, mul_neg, neg_neg]
    have hright : IntegrableOn (fun s : ℝ =>
        lam * u₁ * V₀ * Real.exp (l₁ * s₀) * Real.exp ((l₀ - l₁) * s)) (Ioi s₀) volume :=
      (integrableOn_exp_mul_Ioi (by linarith : l₀ - l₁ < 0) s₀).const_mul _
    have h1 := (integrable_indicator_iff measurableSet_Iic).2 hleft
    have h2 := (integrable_indicator_iff measurableSet_Ioi).2 hright
    refine (h1.add h2).congr (ae_of_all _ fun s => ?_)
    by_cases hs : s ≤ s₀
    · simp [dom, hs, not_lt.2 hs]
    · simp [dom, hs, lt_of_not_ge hs]
  have hlim_tendsto : Tendsto (fun t : ℝ =>
      ∫ s, (Iic t).indicator (fun s => u₁ * V₀ * Real.exp (l₀ * s) *
        (1 - bdPGF l₁ (t - s) (Real.exp (-(lam * Real.exp (-(l₁ * (t - s₀)))))))) s)
      atTop (𝓝 (∫ s, limF s)) := by
    refine tendsto_integral_filter_of_dominated_convergence dom ?_ ?_ hdom_int ?_
    · refine Eventually.of_forall fun t => ?_
      have hmeas_bd : Measurable fun s : ℝ =>
          bdPGF l₁ (t - s) (Real.exp (-(lam * Real.exp (-(l₁ * (t - s₀)))))) := by
        unfold bdPGF
        fun_prop
      exact ((measurable_const.mul
        (Real.measurable_exp.comp (measurable_const.mul measurable_id))).mul
        (measurable_const.sub hmeas_bd)).indicator measurableSet_Iic |>.aestronglyMeasurable
    · refine Eventually.of_forall fun t => ae_of_all _ fun s => ?_
      by_cases hst : s ≤ t
      · simp only [mem_Iic, hst, Set.indicator_of_mem]
        let c_t : ℝ := Real.exp (-(l₁ * (t - s₀)))
        let z_t : ℝ := Real.exp (-(lam * c_t))
        have hz0 : 0 ≤ z_t := (Real.exp_pos _).le
        have hz1 : z_t ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
        have hbd := bdPGF_mem_Icc hl₁0 hl₁ (sub_nonneg.2 hst) hz0 hz1
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 hbd.2))]
        by_cases hs0 : s ≤ s₀
        · simp only [dom, hs0, ↓reduceIte]
          have hle1 : 1 - bdPGF l₁ (t - s) z_t ≤ 1 := by linarith [hbd.1]
          exact mul_le_of_le_one_right (by positivity) hle1
        · simp only [dom, hs0, ↓reduceIte]
          have h1mbd : 1 - bdPGF l₁ (t - s) z_t =
              l₁ * (1 - z_t) / ((1 - z_t) * (1 - Real.exp (-(l₁ * (t - s)))) +
                l₁ * Real.exp (-(l₁ * (t - s)))) := by
            unfold bdPGF
            have hden := (bdPGF_denom_pos hl₁0 (sub_nonneg.2 hst) hz1).ne'
            field_simp [hden]
            ring
          have hden_ge : l₁ * Real.exp (-(l₁ * (t - s))) ≤
              (1 - z_t) * (1 - Real.exp (-(l₁ * (t - s)))) +
                l₁ * Real.exp (-(l₁ * (t - s))) := by
            have h1 : 0 ≤ 1 - z_t := sub_nonneg.2 hz1
            have h2 : 0 ≤ 1 - Real.exp (-(l₁ * (t - s))) :=
              sub_nonneg.2 (Real.exp_le_one_iff.2 (by nlinarith))
            nlinarith
          have h1mz_le : 1 - z_t ≤ lam * c_t := by
            have h := Real.add_one_le_exp (-(lam * c_t))
            dsimp only [z_t]; linarith
          have hbd_le : 1 - bdPGF l₁ (t - s) z_t ≤ lam * Real.exp (l₁ * (s₀ - s)) := by
            rw [h1mbd]
            calc l₁ * (1 - z_t) / ((1 - z_t) * (1 - Real.exp (-(l₁ * (t - s)))) +
                  l₁ * Real.exp (-(l₁ * (t - s))))
                ≤ l₁ * (1 - z_t) / (l₁ * Real.exp (-(l₁ * (t - s)))) :=
                  div_le_div_of_nonneg_left (by nlinarith) (by positivity) hden_ge
              _ = (1 - z_t) / Real.exp (-(l₁ * (t - s))) :=
                  mul_div_mul_left _ _ hl₁0.ne'
              _ ≤ (lam * c_t) / Real.exp (-(l₁ * (t - s))) :=
                  div_le_div_of_nonneg_right h1mz_le (Real.exp_pos _).le
              _ = lam * Real.exp (l₁ * (s₀ - s)) := by
                  dsimp only [c_t]
                  rw [mul_div_assoc, ← Real.exp_sub]
                  congr 2; ring
          have hexp_eq : u₁ * V₀ * Real.exp (l₀ * s) * (lam * Real.exp (l₁ * (s₀ - s))) =
              lam * u₁ * V₀ * Real.exp (l₁ * s₀) * Real.exp ((l₀ - l₁) * s) := by
            calc u₁ * V₀ * Real.exp (l₀ * s) * (lam * Real.exp (l₁ * (s₀ - s)))
                = lam * u₁ * V₀ * (Real.exp (l₀ * s) * Real.exp (l₁ * (s₀ - s))) := by ring
              _ = lam * u₁ * V₀ * Real.exp (l₁ * s₀ + (l₀ - l₁) * s) := by
                  rw [← Real.exp_add]; congr 2; ring
              _ = lam * u₁ * V₀ * Real.exp (l₁ * s₀) * Real.exp ((l₀ - l₁) * s) := by
                  rw [Real.exp_add]; ring
          calc u₁ * V₀ * Real.exp (l₀ * s) * (1 - bdPGF l₁ (t - s) z_t)
              ≤ u₁ * V₀ * Real.exp (l₀ * s) * (lam * Real.exp (l₁ * (s₀ - s))) :=
                mul_le_mul_of_nonneg_left hbd_le (by positivity)
            _ = lam * u₁ * V₀ * Real.exp (l₁ * s₀) * Real.exp ((l₀ - l₁) * s) := hexp_eq
      · simp only [mem_Iic, hst, Set.indicator_of_notMem, not_false_eq_true, norm_zero]
        dsimp only [dom]; split_ifs <;> positivity
    · refine ae_of_all _ fun s => ?_
      have hc_lim : Tendsto (fun t : ℝ => Real.exp (-(l₁ * (t - s₀)))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun t : ℝ => l₁ * (t - s₀)) atTop atTop :=
          (tendsto_id.atTop_add (tendsto_const_nhds (x := -s₀))).const_mul_atTop hl₁0
        exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (by simpa [sub_eq_add_neg] using h1)
      have hq_lim : Tendsto (fun t : ℝ =>
          (1 - Real.exp (-(lam * Real.exp (-(l₁ * (t - s₀)))))) /
            Real.exp (-(l₁ * (t - s₀)))) atTop (𝓝 lam) := by
        have hderiv : HasDerivAt (fun x : ℝ => 1 - Real.exp (-(lam * x))) lam 0 := by
          have h := ((hasDerivAt_id (0 : ℝ)).const_mul lam).neg.exp.const_sub 1
          simpa using h
        have hslope : Tendsto (fun x : ℝ => (1 - Real.exp (-(lam * x))) / x) (𝓝[≠] 0) (𝓝 lam) := by
          have h := hasDerivAt_iff_tendsto_slope_zero.mp hderiv
          simpa [smul_eq_mul, inv_mul_eq_div, Real.exp_zero] using h
        refine hslope.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hc_lim ?_)
        exact Eventually.of_forall fun t => (Real.exp_pos _).ne'
      have he_lim : Tendsto (fun t : ℝ => Real.exp (-(l₁ * (t - s)))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun t : ℝ => l₁ * (t - s)) atTop atTop :=
          (tendsto_id.atTop_add (tendsto_const_nhds (x := -s))).const_mul_atTop hl₁0
        exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (by simpa [sub_eq_add_neg] using h1)
      have hnum : Tendsto (fun t : ℝ =>
          l₁ * ((1 - Real.exp (-(lam * Real.exp (-(l₁ * (t - s₀)))))) /
            Real.exp (-(l₁ * (t - s₀)))) * Real.exp (l₁ * (s₀ - s)))
          atTop (𝓝 (l₁ * lam * Real.exp (l₁ * (s₀ - s)))) :=
        ((hq_lim.const_mul l₁).mul_const _)
      have hden : Tendsto (fun t : ℝ =>
          ((1 - Real.exp (-(lam * Real.exp (-(l₁ * (t - s₀)))))) /
            Real.exp (-(l₁ * (t - s₀)))) * Real.exp (l₁ * (s₀ - s)) *
            (1 - Real.exp (-(l₁ * (t - s)))) + l₁)
          atTop (𝓝 (lam * Real.exp (l₁ * (s₀ - s)) + l₁)) := by
        have h1 := ((hq_lim.mul_const (Real.exp (l₁ * (s₀ - s)))).mul
          ((tendsto_const_nhds (x := (1 : ℝ))).sub he_lim)).add (tendsto_const_nhds (x := l₁))
        simpa using h1
      have hfrac := (hnum.div hden (by positivity)).const_mul (u₁ * V₀ * Real.exp (l₀ * s))
      refine hfrac.congr' ?_
      filter_upwards [Ici_mem_atTop s] with t ht
      have hst : s ≤ t := ht
      simp only [mem_Iic, hst, Set.indicator_of_mem]
      congr 1
      let c_t : ℝ := Real.exp (-(l₁ * (t - s₀)))
      let z_t : ℝ := Real.exp (-(lam * c_t))
      let e_t : ℝ := Real.exp (-(l₁ * (t - s)))
      have hz1 : z_t ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
      have hden_ne : (1 - z_t) * (1 - e_t) + l₁ * e_t ≠ 0 := by
        have hpos := bdPGF_denom_pos hl₁0 (sub_nonneg.2 hst) hz1
        have hrew : (1 - z_t) * (1 - e_t) + l₁ * e_t =
            1 - (1 - l₁) * e_t - (1 - e_t) * z_t := by ring
        rw [hrew]; exact hpos.ne'
      have he_ne : e_t ≠ 0 := (Real.exp_pos _).ne'
      have hc_ne : c_t ≠ 0 := (Real.exp_pos _).ne'
      have hratio : c_t / e_t = Real.exp (l₁ * (s₀ - s)) := by
        dsimp only [c_t, e_t]; rw [← Real.exp_sub]; congr 1; ring
      have h1mbd : 1 - bdPGF l₁ (t - s) z_t =
          l₁ * (1 - z_t) / ((1 - z_t) * (1 - e_t) + l₁ * e_t) := by
        unfold bdPGF
        have hrew : 1 - (1 - l₁) * e_t - (1 - e_t) * z_t =
            (1 - z_t) * (1 - e_t) + l₁ * e_t := by ring
        change 1 - (1 - l₁ * (1 - z_t) / (1 - (1 - l₁) * e_t - (1 - e_t) * z_t)) = _
        rw [hrew]; ring
      change (l₁ * ((1 - z_t) / c_t) * Real.exp (l₁ * (s₀ - s))) /
          ((1 - z_t) / c_t * Real.exp (l₁ * (s₀ - s)) * (1 - e_t) + l₁) =
        1 - bdPGF l₁ (t - s) z_t
      rw [h1mbd]
      have hden2_ne : (1 - z_t) / c_t * Real.exp (l₁ * (s₀ - s)) * (1 - e_t) + l₁ ≠ 0 := by
        have h1 : 0 ≤ (1 - z_t) / c_t * Real.exp (l₁ * (s₀ - s)) * (1 - e_t) := by
          have hz1' : 0 ≤ 1 - z_t := sub_nonneg.2 hz1
          have he1 : 0 ≤ 1 - e_t := sub_nonneg.2 (Real.exp_le_one_iff.2 (by nlinarith))
          positivity
        linarith
      rw [← hratio]
      field_simp [hden_ne, hden2_ne, he_ne, hc_ne]
  -- Evaluate `∫ s, limF s` via Tonelli + `integral_familyTail` + `familyTail_shift`
  have hlim_val : ∫ s, limF s =
      founderTailConst l₀ l₁ * V₀ * Real.Gamma (1 - l₀ / l₁) * lam ^ (l₀ / l₁) := by
    have hlim_nn : ∀ s : ℝ, 0 ≤ limF s := fun s => by dsimp only [limF]; positivity
    have hlim_int : Integrable limF volume := by
      refine hdom_int.mono' (by dsimp only [limF]; fun_prop) (ae_of_all _ fun s => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hlim_nn s)]
      by_cases hs0 : s ≤ s₀
      · simp only [dom, hs0, ↓reduceIte, limF]
        have h1 : l₁ * lam * Real.exp (l₁ * (s₀ - s)) /
            (lam * Real.exp (l₁ * (s₀ - s)) + l₁) ≤ 1 := by
          rw [div_le_one (by positivity)]
          have : 0 ≤ lam * Real.exp (l₁ * (s₀ - s)) := by positivity
          nlinarith
        exact mul_le_of_le_one_right (by positivity) h1
      · simp only [dom, hs0, ↓reduceIte, limF]
        have h1 : l₁ * lam * Real.exp (l₁ * (s₀ - s)) /
            (lam * Real.exp (l₁ * (s₀ - s)) + l₁) ≤ lam * Real.exp (l₁ * (s₀ - s)) := by
          rw [div_le_iff₀ (by positivity)]
          have : 0 ≤ lam * Real.exp (l₁ * (s₀ - s)) := by positivity
          nlinarith
        have hexp_eq : u₁ * V₀ * Real.exp (l₀ * s) * (lam * Real.exp (l₁ * (s₀ - s))) =
            lam * u₁ * V₀ * Real.exp (l₁ * s₀) * Real.exp ((l₀ - l₁) * s) := by
          calc u₁ * V₀ * Real.exp (l₀ * s) * (lam * Real.exp (l₁ * (s₀ - s)))
              = lam * u₁ * V₀ * (Real.exp (l₀ * s) * Real.exp (l₁ * (s₀ - s))) := by ring
            _ = lam * u₁ * V₀ * Real.exp (l₁ * s₀ + (l₀ - l₁) * s) := by
                rw [← Real.exp_add]; congr 2; ring
            _ = lam * u₁ * V₀ * Real.exp (l₁ * s₀) * Real.exp ((l₀ - l₁) * s) := by
                rw [Real.exp_add]; ring
        calc u₁ * V₀ * Real.exp (l₀ * s) *
              (l₁ * lam * Real.exp (l₁ * (s₀ - s)) / (lam * Real.exp (l₁ * (s₀ - s)) + l₁))
            ≤ u₁ * V₀ * Real.exp (l₀ * s) * (lam * Real.exp (l₁ * (s₀ - s))) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = lam * u₁ * V₀ * Real.exp (l₁ * s₀) * Real.exp ((l₀ - l₁) * s) := hexp_eq
    have hrhs_pos :
        0 < founderTailConst l₀ l₁ * V₀ * Real.Gamma (1 - l₀ / l₁) * lam ^ (l₀ / l₁) := by
      have hgam1 : 0 < Real.Gamma (1 - l₀ / l₁) := Real.Gamma_pos_of_pos (by linarith)
      positivity
    rw [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hlim_nn) hrhs_pos.le,
      ofReal_integral_eq_lintegral_ofReal hlim_int (ae_of_all _ hlim_nn)]
    let K : ℝ → ℝ → ℝ := fun s x =>
      lam * Real.exp (-(lam * x)) *
        (u₁ * l₁ * V₀ * Real.exp (l₀ * s) *
          Real.exp (-(l₁ * (Real.exp (-(l₁ * s₀)) * x) * Real.exp (l₁ * s))))
    have hK_nn : ∀ s x : ℝ, 0 ≤ K s x := fun s x => by dsimp only [K]; positivity
    have hlim_rep : ∀ s : ℝ, ENNReal.ofReal (limF s) =
        ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (K s x) := by
      intro s
      let r_s : ℝ := lam + l₁ * Real.exp (l₁ * (s - s₀))
      have hr_pos : 0 < r_s := by dsimp only [r_s]; positivity
      have hK_eq : ∀ x : ℝ, K s x =
          (lam * u₁ * l₁ * V₀ * Real.exp (l₀ * s)) * Real.exp (-r_s * x) := by
        intro x
        dsimp only [K, r_s]
        have he1 : Real.exp (-(l₁ * (Real.exp (-(l₁ * s₀)) * x) * Real.exp (l₁ * s))) =
            Real.exp (-(l₁ * Real.exp (l₁ * (s - s₀)) * x)) := by
          congr 1
          rw [show Real.exp (l₁ * (s - s₀)) = Real.exp (-(l₁ * s₀)) * Real.exp (l₁ * s) by
            rw [← Real.exp_add]; congr 1; ring]
          ring
        rw [he1, show lam * Real.exp (-(lam * x)) *
            (u₁ * l₁ * V₀ * Real.exp (l₀ * s) *
              Real.exp (-(l₁ * Real.exp (l₁ * (s - s₀)) * x))) =
            (lam * u₁ * l₁ * V₀ * Real.exp (l₀ * s)) *
              (Real.exp (-(lam * x)) * Real.exp (-(l₁ * Real.exp (l₁ * (s - s₀)) * x))) by ring,
          ← Real.exp_add]
        congr 2; ring
      have hint_K : IntegrableOn (fun x => K s x) (Ioi (0 : ℝ)) volume := by
        simp_rw [hK_eq]
        exact (integrableOn_exp_mul_Ioi (by linarith : -r_s < 0) 0).const_mul _
      rw [← ofReal_integral_eq_lintegral_ofReal hint_K (ae_of_all _ fun x => hK_nn s x)]
      congr 1
      simp_rw [hK_eq]
      rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -r_s < 0) 0]
      simp only [mul_zero, Real.exp_zero]
      dsimp only [limF, r_s]
      have hrat : Real.exp (l₁ * (s - s₀)) = (Real.exp (l₁ * (s₀ - s)))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      have he_ne : Real.exp (l₁ * (s₀ - s)) ≠ 0 := (Real.exp_pos _).ne'
      have hden2 : lam * Real.exp (l₁ * (s₀ - s)) + l₁ ≠ 0 := by positivity
      rw [hrat]
      field_simp [he_ne, hden2]
    simp_rw [hlim_rep]
    rw [lintegral_lintegral_swap (μ := volume) (ν := volume.restrict (Ioi (0 : ℝ)))
      (f := fun s x => ENNReal.ofReal (K s x)) (by dsimp only [K]; fun_prop)]
    have hinner_x : ∀ x ∈ Ioi (0 : ℝ),
        ∫⁻ s, ENNReal.ofReal (K s x) =
          ENNReal.ofReal (lam * Real.exp (-(lam * x)) *
            (founderTailConst l₀ l₁ * V₀ * x ^ (-(l₀ / l₁)))) := by
      intro x hx
      have hx0 : 0 < x := hx
      have hK_split : ∀ s : ℝ, ENNReal.ofReal (K s x) =
          ENNReal.ofReal (lam * Real.exp (-(lam * x))) *
            ENNReal.ofReal (u₁ * l₁ * V₀ * Real.exp (l₀ * s) *
              Real.exp (-(l₁ * (Real.exp (-(l₁ * s₀)) * x) * Real.exp (l₁ * s)))) := fun s =>
        ENNReal.ofReal_mul (by positivity)
      simp_rw [hK_split]
      rw [lintegral_const_mul'' _ (f := fun s =>
          ENNReal.ofReal (u₁ * l₁ * V₀ * Real.exp (l₀ * s) *
            Real.exp (-(l₁ * (Real.exp (-(l₁ * s₀)) * x) * Real.exp (l₁ * s)))))
          (by fun_prop)]
      have hint_s : Integrable (fun s : ℝ =>
          u₁ * l₁ * V₀ * Real.exp (l₀ * s) *
            Real.exp (-(l₁ * (Real.exp (-(l₁ * s₀)) * x) * Real.exp (l₁ * s)))) volume := by
        let a : ℝ := l₁ * (Real.exp (-(l₁ * s₀)) * x)
        have ha : 0 < a := by dsimp only [a]; positivity
        have hleft : IntegrableOn (fun s : ℝ => u₁ * l₁ * V₀ * Real.exp (l₀ * s))
            (Iic (0 : ℝ)) volume := by
          have h1 : IntegrableOn (fun u : ℝ => Real.exp (-l₀ * u)) (Ioi (0 : ℝ)) volume :=
            integrableOn_exp_mul_Ioi (by linarith) 0
          have h2 : Integrable (fun u : ℝ => (Ioi (0 : ℝ)).indicator
              (fun y => Real.exp (-l₀ * y)) u) volume :=
            (integrable_indicator_iff measurableSet_Ioi).2 h1
          have h3 := (h2.comp_neg).const_mul (u₁ * l₁ * V₀)
          refine (h3.integrableOn.congr_fun (fun s hs => ?_) measurableSet_Iio).congr_set_ae
            Iio_ae_eq_Iic.symm
          have hs' : (0 : ℝ) < -s := neg_pos.2 hs
          simp only [mem_Ioi, hs', Set.indicator_of_mem, neg_mul, mul_neg, neg_neg]
        have hright : IntegrableOn (fun s : ℝ =>
            (u₁ * l₁ * V₀ / a) * Real.exp ((l₀ - l₁) * s)) (Ioi (0 : ℝ)) volume :=
          (integrableOn_exp_mul_Ioi (by linarith : l₀ - l₁ < 0) 0).const_mul _
        let dom_s : ℝ → ℝ := fun s =>
          if s ≤ 0 then u₁ * l₁ * V₀ * Real.exp (l₀ * s)
          else (u₁ * l₁ * V₀ / a) * Real.exp ((l₀ - l₁) * s)
        have hdom_s : Integrable dom_s volume := by
          have h1 := (integrable_indicator_iff measurableSet_Iic).2 hleft
          have h2 := (integrable_indicator_iff measurableSet_Ioi).2 hright
          refine (h1.add h2).congr (ae_of_all _ fun s => ?_)
          by_cases hs : s ≤ 0
          · simp [dom_s, hs, not_lt.2 hs]
          · simp [dom_s, hs, lt_of_not_ge hs]
        refine hdom_s.mono' (by fun_prop) (ae_of_all _ fun s => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        by_cases hs : s ≤ 0
        · simp only [dom_s, hs, ↓reduceIte]
          have hle1 : Real.exp (-(a * Real.exp (l₁ * s))) ≤ 1 :=
            Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
          dsimp only [a] at hle1
          exact mul_le_of_le_one_right (by positivity) hle1
        · simp only [dom_s, hs, ↓reduceIte]
          have hexp_le : Real.exp (-(a * Real.exp (l₁ * s))) ≤
              (a * Real.exp (l₁ * s))⁻¹ := by
            rw [Real.exp_neg]
            exact inv_anti₀ (by positivity)
              (by linarith [Real.add_one_le_exp (a * Real.exp (l₁ * s))])
          calc u₁ * l₁ * V₀ * Real.exp (l₀ * s) * Real.exp (-(a * Real.exp (l₁ * s)))
              ≤ u₁ * l₁ * V₀ * Real.exp (l₀ * s) * (a * Real.exp (l₁ * s))⁻¹ :=
                mul_le_mul_of_nonneg_left hexp_le (by positivity)
            _ = (u₁ * l₁ * V₀ / a) * Real.exp ((l₀ - l₁) * s) := by
                rw [mul_inv, ← Real.exp_neg,
                  show u₁ * l₁ * V₀ * Real.exp (l₀ * s) * (a⁻¹ * Real.exp (-(l₁ * s))) =
                    (u₁ * l₁ * V₀ / a) * (Real.exp (l₀ * s) * Real.exp (-(l₁ * s))) by
                    rw [div_eq_mul_inv]; ring,
                  ← Real.exp_add]
                congr 2; ring
      rw [← ofReal_integral_eq_lintegral_ofReal hint_s (ae_of_all _ fun _ => by positivity),
        integral_familyTail hl₀ hl₁0 (mul_pos (Real.exp_pos _) hx0) u₁ V₀,
        familyTail_shift hl₀ hl₁0 hu₁ hx0 V₀, ← ENNReal.ofReal_mul (by positivity)]
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner_x]
    have hint_x : IntegrableOn (fun x : ℝ =>
        lam * Real.exp (-(lam * x)) * (founderTailConst l₀ l₁ * V₀ * x ^ (-(l₀ / l₁))))
        (Ioi (0 : ℝ)) volume := by
      have hgam : Integrable (fun u : ℝ => (Ioi (0 : ℝ)).indicator
          (fun y => Real.exp (-y) * y ^ ((1 - l₀ / l₁) - 1)) u) volume :=
        (integrable_indicator_iff measurableSet_Ioi).2
          (Real.GammaIntegral_convergent (by linarith : 0 < 1 - l₀ / l₁))
      have hscaled := (hgam.comp_mul_left' hlam_pos.ne').const_mul
        (lam * (founderTailConst l₀ l₁ * V₀) * (lam ^ (-(l₀ / l₁)))⁻¹)
      refine hscaled.integrableOn.congr_fun (fun x hx => ?_) measurableSet_Ioi
      have hx0 : 0 < x := hx
      have hmul : 0 < lam * x := mul_pos hlam_pos hx0
      simp only [mem_Ioi, hmul, Set.indicator_of_mem, sub_sub_cancel_left]
      rw [Real.mul_rpow hlam_pos.le hx0.le]
      have hne : lam ^ (-(l₀ / l₁)) ≠ 0 := (Real.rpow_pos_of_pos hlam_pos _).ne'
      field_simp [hne]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_x
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx =>
        mul_nonneg (by positivity) (mul_nonneg hc_pos.le (Real.rpow_nonneg hx.le _)))]
    congr 1
    have hrew_x : ∀ x : ℝ, lam * Real.exp (-(lam * x)) *
        (founderTailConst l₀ l₁ * V₀ * x ^ (-(l₀ / l₁))) =
        (lam * (founderTailConst l₀ l₁ * V₀)) *
          (x ^ ((1 - l₀ / l₁) - 1) * Real.exp (-(lam * x))) := fun x => by
      rw [sub_sub_cancel_left]; ring
    simp_rw [hrew_x]
    rw [integral_const_mul,
      integral_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < 1 - l₀ / l₁) hlam_pos,
      one_div, Real.inv_rpow hlam_pos.le, ← Real.rpow_neg hlam_pos.le]
    have hpow : lam * lam ^ (-(1 - l₀ / l₁)) = lam ^ (l₀ / l₁) := by
      conv_lhs => arg 1; rw [← Real.rpow_one lam]
      rw [← Real.rpow_add hlam_pos]
      congr 1; ring
    calc lam * (founderTailConst l₀ l₁ * V₀) * (lam ^ (-(1 - l₀ / l₁)) * Real.Gamma (1 - l₀ / l₁))
        = founderTailConst l₀ l₁ * V₀ * Real.Gamma (1 - l₀ / l₁) *
            (lam * lam ^ (-(1 - l₀ / l₁))) := by ring
      _ = founderTailConst l₀ l₁ * V₀ * Real.Gamma (1 - l₀ / l₁) * lam ^ (l₀ / l₁) := by rw [hpow]
  rwa [hlim_val] at hlim_tendsto

/-- **Limit of the type-1 population (Theorem 1).** Let `0 < l₀ < l₁ ≤ 1`, `0 < u₁` and
`0 < V₀`, let `s_{1/2} = medianSuccessTime l₀ l₁ u₁` and `α = l₀ / l₁`. Under `twoTypeLaw`, the
scaled type-1 population `e^{-l₁ (t - s_{1/2})} Z₁*(t)` (`typeOneSize l₀ l₁ u₁ V₀ t`) converges
in distribution, as `t → ∞`, to `founderSum (c_α V₀) α` under `arrivalLaw`, the sum of the points
of a Poisson process on `(0, ∞)` with `ρ̄(x, ∞) = c_α V₀ x^{-α}`, where
`c_α = founderTailConst l₀ l₁ = α l₀ l₁^{-α} Γ(α)` does not involve `u₁`: for every bounded
continuous `g : ℝ → ℝ` the expectations of `g` converge. The value `V₀` is fixed, so the
statement is the one conditional on `V₀`.

Source: H.-R. Tung, R. Durrett, PLoS Comput. Biol. 17 (2021) e1008701, Limit theorems,
Theorem 1, Eq. (3) and the display after Theorem 1. -/
public theorem tendsto_typeOneSize {l₀ l₁ u₁ V₀ : ℝ} (hl₀ : 0 < l₀) (hl : l₀ < l₁)
    (hl₁ : l₁ ≤ 1) (hu₁ : 0 < u₁) (hV₀ : 0 < V₀) (g : ℝ →ᵇ ℝ) :
    Tendsto (fun t => ∫ p, g (exp (-(l₁ * (t - medianSuccessTime l₀ l₁ u₁))) *
        typeOneSize l₀ l₁ u₁ V₀ t p) ∂twoTypeLaw) atTop
      (𝓝 (∫ e, g (founderSum (founderTailConst l₀ l₁ * V₀) (l₀ / l₁) e) ∂arrivalLaw)) := by
  have hl₁0 : 0 < l₁ := hl₀.trans hl
  have hα₀ : 0 < l₀ / l₁ := div_pos hl₀ hl₁0
  have hc_pos : 0 < founderTailConst l₀ l₁ * V₀ := by
    unfold founderTailConst
    have hgam : 0 < Real.Gamma (l₀ / l₁) := Real.Gamma_pos_of_pos hα₀
    positivity
  refine tendsto_integral_of_tendsto_laplace
    (X := fun t p => exp (-(l₁ * (t - medianSuccessTime l₀ l₁ u₁))) * typeOneSize l₀ l₁ u₁ V₀ t p)
    (V := founderSum (founderTailConst l₀ l₁ * V₀) (l₀ / l₁))
    (fun t => measurable_const.mul (measurable_typeOneSize l₀ l₁ u₁ V₀ t))
    (measurable_founderSum _ _)
    (fun t => ae_of_all _ fun p => mul_nonneg (Real.exp_pos _).le
      (tsum_nonneg fun i => by split_ifs <;> positivity))
    (by
      filter_upwards [ae_arrivalLaw_pos] with e hpos
      refine tsum_nonneg fun j => ?_
      unfold founderPoint
      exact Real.rpow_nonneg (div_nonneg (Finset.sum_nonneg fun k _ => (hpos k).le) hc_pos.le) _)
    (fun θ hθ => tendsto_integral_exp_neg_typeOneSize hl₀ hl hl₁ hu₁ hV₀ hθ)
    g

end WantedExt.Biology.CancerGenomics.FounderMutationSFSWanted

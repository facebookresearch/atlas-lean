/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.RewardStack

/-!
# The reward-stack model has the canonical law

In the reward-stack model `rewardStackLaw ν π n` of a stochastic `k`-armed bandit `ν` played by a
policy `π`, the history `(A_1, X_1, …, A_n, X_n)` has the canonical law `canonicalLaw ν π n`
(Lattimore and Szepesvári, Section 4.6 and Exercise 4.4). A policy whose kernels are point masses,
`π.kernel t = Kernel.deterministic (f t) _` for measurable maps `f t` from the histories of `t`
rounds to the arms, is the source's deterministic policy; the statement holds for every policy, as
the policy's kernel reads the history and not the stacks.

## Main statements

* `map_stack_shift`: under the law of the stacks, the first entry of arm `a`'s stack is
  independent of the stacks with that entry removed, and the latter have the law of the stacks.
* `map_history_unused_rewardStackLaw`: under the reward-stack model of horizon `n`, the history
  and the unused entries of the stacks, those after the `pullCount i h` entries of arm `i` already
  read, are independent, the history has the canonical law and the unused entries have the law of
  the stacks.
* `map_snd_rewardStackLaw`: the history of the reward-stack model has the canonical law.

## Proof outline

By induction on the horizon. At round `n + 1`, the policy's kernel reads the history only, so
the arm is drawn independently of the unused entries given the history; the reward is the first
unused entry of the chosen arm's stack, which is independent of the history, the arm and the
other unused entries, with the arm's reward law, by `map_stack_shift`.

## References

* T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
  Section 4.6 (the reward-stack model) and Exercise 4.4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Cslib.MachineLearning.Bandit

variable {k : ℕ} (ν : StochasticBandit k) (π : Policy k)

/- Reading a stack at a position and an arm is measurable in the stack, the position and the
arm. -/
private theorem measurable_stack_eval :
    Measurable (fun r : (ℕ → Fin k → ℝ) × (ℕ × Fin k) ↦ r.1 r.2.1 r.2.2) := by
  refine measurable_from_prod_countable_left fun p ↦ ?_
  have e1 : Measurable (fun x : ℕ → Fin k → ℝ ↦ x p.1) := measurable_pi_apply p.1
  have e2 : Measurable (fun y : Fin k → ℝ ↦ y p.2) := measurable_pi_apply p.2
  exact e2.comp e1

/- Under the law of the stacks, the first entry of arm `a`'s stack is independent of the stacks
with that entry removed, which have the law of the stacks: the entry has the law `P_a` and the
shifted stacks the product law. -/
theorem map_stack_shift (a : Fin k) :
    (Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law).map
        (fun x : ℕ → Fin k → ℝ ↦ (x 0 a, fun s i ↦ x (s + if a = i then 1 else 0) i)) =
      (ν.law a).prod (Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law) := by
  have hg : Measurable (fun x : ℕ → Fin k → ℝ ↦ x 0 a) := by
    have e1 : Measurable (fun x : ℕ → Fin k → ℝ ↦ x 0) := measurable_pi_apply 0
    have e2 : Measurable (fun y : Fin k → ℝ ↦ y a) := measurable_pi_apply a
    exact e2.comp e1
  have hh : Measurable
      (fun x : ℕ → Fin k → ℝ ↦ fun s i ↦ x (s + (if a = i then 1 else 0)) i) := by
    refine Measurable.of_eval fun s ↦ Measurable.of_eval fun i ↦ ?_
    have e1 : Measurable
        (fun x : ℕ → Fin k → ℝ ↦ x (s + (if a = i then 1 else 0))) :=
      measurable_pi_apply _
    have e2 : Measurable (fun y : Fin k → ℝ ↦ y i) := measurable_pi_apply i
    exact e2.comp e1
  have hmeas_all : ∀ p : ℕ × Fin k,
      Measurable (fun x : ℕ → Fin k → ℝ ↦ x p.1 p.2) := by
    intro p
    have e1 : Measurable (fun x : ℕ → Fin k → ℝ ↦ x p.1) := measurable_pi_apply p.1
    have e2 : Measurable (fun y : Fin k → ℝ ↦ y p.2) := measurable_pi_apply p.2
    exact e2.comp e1
  have hdisj : Disjoint ({(0, a)} : Set (ℕ × Fin k))
      ((({(0, a)} : Set (ℕ × Fin k)))ᶜ) := disjoint_compl_right
  have hmem : ∀ (s : ℕ) (i : Fin k),
      (s + (if a = i then 1 else 0), i) ∈ ({(0, a)} : Set (ℕ × Fin k))ᶜ := by
    intro s i
    rw [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro hcon
    simp only [Prod.mk.injEq] at hcon
    obtain ⟨h1, h2⟩ := hcon
    subst h2
    simp at h1
  have hphi : Measurable (fun y : (↥({(0, a)} : Set (ℕ × Fin k)) → ℝ) ↦
      y ⟨(0, a), Set.mem_singleton_iff.mpr rfl⟩) :=
    measurable_pi_apply _
  have hpsi : Measurable
      (fun (y : ↥(({(0, a)} : Set (ℕ × Fin k))ᶜ) → ℝ) (s : ℕ) (i : Fin k) ↦
        y ⟨(s + (if a = i then 1 else 0), i), hmem s i⟩) :=
    Measurable.of_eval fun s ↦ Measurable.of_eval fun i ↦ measurable_pi_apply _
  have hIndepST := iIndepFun.indepFun_set ({(0, a)} : Set (ℕ × Fin k))
    ((({(0, a)} : Set (ℕ × Fin k)))ᶜ) hdisj (iIndepFun_stack ν) hmeas_all
  have hIndep : IndepFun (fun x : ℕ → Fin k → ℝ ↦ x 0 a)
      (fun x : ℕ → Fin k → ℝ ↦ fun s i ↦ x (s + (if a = i then 1 else 0)) i)
      (Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law) :=
    hIndepST.comp hphi hpsi
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hg.aemeasurable
    hh.aemeasurable).mp hIndep
  have hmap0 : (Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law).map
      (fun x : ℕ → Fin k → ℝ ↦ x 0 a) = ν.law a :=
    map_stack_apply ν 0 a
  have hmu : (Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law)
      = (Measure.infinitePi fun p : ℕ × Fin k ↦ ν.law p.2).map
        ⇑(MeasurableEquiv.curry ℕ (Fin k) ℝ) := by
    have h := Measure.infinitePi_map_curry (fun (_ : ℕ) (i : Fin k) ↦ ν.law i)
    simp only [Measure.infinitePi_eq_pi] at h
    exact h.symm
  have he_inj : Function.Injective
      (fun q : ℕ × Fin k ↦ (q.1 + (if a = q.2 then 1 else 0), q.2)) := by
    intro q q' hcon
    simp only [Prod.mk.injEq] at hcon
    obtain ⟨h1, h2⟩ := hcon
    have hdel : (if a = q.2 then 1 else 0) = (if a = q'.2 then 1 else 0) := by
      rw [h2]
    rw [hdel] at h1
    have hfst : q.1 = q'.1 := Nat.add_right_cancel h1
    exact Prod.ext hfst h2
  have hshift : Measure.map
      (fun y : ℕ × Fin k → ℝ ↦ fun (q : ℕ × Fin k) ↦ y (q.1 + (if a = q.2 then 1 else 0), q.2))
      (Measure.infinitePi fun p : ℕ × Fin k ↦ ν.law p.2)
      = Measure.infinitePi fun p : ℕ × Fin k ↦ ν.law p.2 :=
    Measure.map_infinitePi_infinitePi_of_inj he_inj
  have hc : Measurable ⇑(MeasurableEquiv.curry ℕ (Fin k) ℝ) :=
    (MeasurableEquiv.curry ℕ (Fin k) ℝ).measurable
  have hreindex : Measurable
      (fun y : ℕ × Fin k → ℝ ↦ fun (q : ℕ × Fin k) ↦ y (q.1 + (if a = q.2 then 1 else 0), q.2)) :=
    Measurable.of_eval fun q ↦ measurable_pi_apply _
  have hcomp : (fun x : ℕ → Fin k → ℝ ↦
        fun s i ↦ x (s + (if a = i then 1 else 0)) i) ∘
      ⇑(MeasurableEquiv.curry ℕ (Fin k) ℝ) =
      ⇑(MeasurableEquiv.curry ℕ (Fin k) ℝ) ∘
        (fun y : ℕ × Fin k → ℝ ↦
          fun (q : ℕ × Fin k) ↦ y (q.1 + (if a = q.2 then 1 else 0), q.2)) := by
    funext y s i
    rfl
  have hmaph : (Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law).map
      (fun x : ℕ → Fin k → ℝ ↦ fun s i ↦ x (s + (if a = i then 1 else 0)) i) =
      Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law := by
    rw [hmu, Measure.map_map hh hc, hcomp, ← Measure.map_map hc hreindex, hshift]
  rw [hmap0, hmaph] at hprod
  exact hprod

/- A composition-product with a kernel that reads only the second coordinate: if the second
coordinate `h` and a function `S` of both coordinates are independent with laws `ρ` and `Q`, then
the pair `(h, a)`, with `a` drawn from the kernel at `h`, is independent of `S`, with law
`ρ ⊗ₘ κ`. -/
private theorem map_compProd_prodMkLeft_eq_prod {X H A Y : Type*} [MeasurableSpace X]
    [MeasurableSpace H] [MeasurableSpace A] [MeasurableSpace Y] (μ : Measure (X × H))
    [IsProbabilityMeasure μ] (κ : Kernel H A) [IsMarkovKernel κ] {S : X × H → Y}
    (hS : Measurable S) (ρ : Measure H) [IsProbabilityMeasure ρ] (Q : Measure Y)
    [IsProbabilityMeasure Q] (h : μ.map (fun p ↦ (p.2, S p)) = ρ.prod Q) :
    (μ ⊗ₘ Kernel.prodMkLeft X κ).map (fun q ↦ ((q.1.2, q.2), S q.1)) = (ρ ⊗ₘ κ).prod Q := by
  symm
  apply Measure.prod_eq
  intro s t hs ht
  have hF : Measurable (fun q : (X × H) × A ↦ ((q.1.2, q.2), S q.1)) :=
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd).prodMk
      (hS.comp measurable_fst)
  have hG : Measurable (fun p : X × H ↦ (p.2, S p)) :=
    measurable_snd.prodMk hS
  have hg : Measurable (fun h0 : H ↦ (κ h0) (Prod.mk h0 ⁻¹' s)) :=
    Kernel.measurable_kernel_prodMk_left hs
  have hind : Measurable (t.indicator (1 : Y → ENNReal)) :=
    measurable_const.indicator ht
  have hf : Measurable (fun z : H × Y ↦
      (κ z.1) (Prod.mk z.1 ⁻¹' s) * t.indicator 1 z.2) :=
    (hg.comp measurable_fst).mul (hind.comp measurable_snd)
  rw [Measure.map_apply hF (hs.prod ht)]
  rw [Measure.compProd_apply (hF (hs.prod ht))]
  have hfib : ∀ p : X × H, (Kernel.prodMkLeft X κ p)
      (Prod.mk p ⁻¹' ((fun q : (X × H) × A ↦ ((q.1.2, q.2), S q.1)) ⁻¹' (s ×ˢ t))) =
      (κ p.2) (Prod.mk p.2 ⁻¹' s) * t.indicator 1 (S p) := by
    intro p
    rw [Kernel.prodMkLeft_apply]
    by_cases hp : S p ∈ t
    · have hset : Prod.mk p ⁻¹' ((fun q : (X × H) × A ↦
            ((q.1.2, q.2), S q.1)) ⁻¹' (s ×ˢ t)) = Prod.mk p.2 ⁻¹' s := by
        ext a
        simp [hp]
      rw [hset, Set.indicator_of_mem hp, Pi.one_apply, mul_one]
    · have hset : Prod.mk p ⁻¹' ((fun q : (X × H) × A ↦
            ((q.1.2, q.2), S q.1)) ⁻¹' (s ×ˢ t)) = ∅ := by
        ext a
        simp [hp]
      rw [hset, measure_empty, Set.indicator_of_notMem hp, mul_zero]
  have hInt : (∫⁻ p, (Kernel.prodMkLeft X κ p)
      (Prod.mk p ⁻¹' ((fun q : (X × H) × A ↦ ((q.1.2, q.2), S q.1)) ⁻¹' (s ×ˢ t))) ∂μ) =
      ∫⁻ z, (κ z.1) (Prod.mk z.1 ⁻¹' s) * t.indicator 1 z.2 ∂(μ.map fun p ↦ (p.2, S p)) := by
    rw [lintegral_map hf hG]
    apply lintegral_congr
    intro p
    exact hfib p
  rw [hInt, h]
  rw [lintegral_prod_mul hg.aemeasurable hind.aemeasurable]
  rw [← Measure.compProd_apply hs, lintegral_indicator_one ht]

/- One round, from the unused stacks: if the history of `n` rounds with the chosen arm has law
`ρ` and is independent of stacks with the law of the stacks, then appending the arm and the first
entry of its stack, and removing that entry from the stacks, gives a history of `n + 1` rounds
with law the image of `ρ ⊗ₘ ν.rewardKernel n`, independent of the remaining stacks, which have
the law of the stacks. -/
theorem map_snoc_stack_shift_prod (n : ℕ) (ρ : Measure (History k n × Fin k))
    [IsProbabilityMeasure ρ] :
    (ρ.prod (Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law)).map
        (fun q ↦ ((Fin.snoc q.1.1 (q.1.2, q.2 0 q.1.2) : History k (n + 1)),
          fun s i ↦ q.2 (s + if q.1.2 = i then 1 else 0) i)) =
      ((ρ ⊗ₘ ν.rewardKernel n).map
          fun p ↦ (Fin.snoc p.1.1 (p.1.2, p.2) : History k (n + 1))).prod
        (Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law) := by
  symm
  apply Measure.prod_eq
  intro T U hT hU
  have hPairEval : Measurable (fun q :
      (History k n × Fin k) × (ℕ → Fin k → ℝ) ↦ (q.2, (0, q.1.2))) :=
    measurable_snd.prodMk
      (measurable_const.prodMk (measurable_snd.comp measurable_fst))
  have hEval : Measurable (fun q :
      (History k n × Fin k) × (ℕ → Fin k → ℝ) ↦ q.2 0 q.1.2) :=
    measurable_stack_eval.comp hPairEval
  have hSnocMap : Measurable (fun p : (History k n × Fin k) × ℝ ↦
      (Fin.snoc p.1.1 (p.1.2, p.2) : History k (n + 1))) :=
    History.measurable_snoc n
  have hSnocF : Measurable (fun q :
      (History k n × Fin k) × (ℕ → Fin k → ℝ) ↦
      (Fin.snoc q.1.1 (q.1.2, q.2 0 q.1.2) : History k (n + 1))) :=
    hSnocMap.comp (measurable_fst.prodMk hEval)
  have hShift : Measurable (fun q :
      (History k n × Fin k) × (ℕ → Fin k → ℝ) ↦
      fun s i ↦ q.2 (s + if q.1.2 = i then 1 else 0) i) := by
    apply Measurable.of_eval
    intro s
    apply Measurable.of_eval
    intro i
    have hArm : Measurable (fun q :
        (History k n × Fin k) × (ℕ → Fin k → ℝ) ↦ q.1.2) :=
      measurable_snd.comp measurable_fst
    have hSet : MeasurableSet {q :
        (History k n × Fin k) × (ℕ → Fin k → ℝ) | q.1.2 = i} :=
      hArm (MeasurableSingletonClass.measurableSet_singleton i)
    have hIte : Measurable (fun q :
        (History k n × Fin k) × (ℕ → Fin k → ℝ) ↦
        if q.1.2 = i then s + 1 else s) :=
      Measurable.ite hSet measurable_const measurable_const
    have hEqNat : (fun q :
        (History k n × Fin k) × (ℕ → Fin k → ℝ) ↦
        s + if q.1.2 = i then 1 else 0) =
        (fun q ↦ if q.1.2 = i then s + 1 else s) := by
      funext q
      by_cases hq : q.1.2 = i <;> simp [hq]
    have hNat : Measurable (fun q :
        (History k n × Fin k) × (ℕ → Fin k → ℝ) ↦
        s + if q.1.2 = i then 1 else 0) := by
      rw [hEqNat]
      exact hIte
    have hIdx : Measurable (fun q :
        (History k n × Fin k) × (ℕ → Fin k → ℝ) ↦
        (s + if q.1.2 = i then 1 else 0, i)) :=
      hNat.prodMk measurable_const
    have hPr : Measurable (fun q :
        (History k n × Fin k) × (ℕ → Fin k → ℝ) ↦
        (q.2, (s + if q.1.2 = i then 1 else 0, i))) :=
      measurable_snd.prodMk hIdx
    exact measurable_stack_eval.comp hPr
  have hF : Measurable (fun q :
      (History k n × Fin k) × (ℕ → Fin k → ℝ) ↦
      ((Fin.snoc q.1.1 (q.1.2, q.2 0 q.1.2) : History k (n + 1)),
        fun s i ↦ q.2 (s + if q.1.2 = i then 1 else 0) i)) :=
    hSnocF.prodMk hShift
  have hPhi : ∀ a : Fin k, Measurable (fun x : ℕ → Fin k → ℝ ↦
      (x 0 a, fun s i ↦ x (s + if a = i then 1 else 0) i)) := by
    intro a
    apply Measurable.prodMk
    · exact (measurable_pi_apply a).comp (measurable_pi_apply 0)
    · apply Measurable.of_eval
      intro s
      apply Measurable.of_eval
      intro i
      exact (measurable_pi_apply i).comp
        (measurable_pi_apply (s + if a = i then 1 else 0))
  rw [Measure.map_apply hF (hT.prod hU)]
  rw [Measure.prod_apply (hF (hT.prod hU))]
  have hFib : ∀ q1 : History k n × Fin k,
      (Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law)
        (Prod.mk q1 ⁻¹' ((fun q :
          (History k n × Fin k) × (ℕ → Fin k → ℝ) ↦
          ((Fin.snoc q.1.1 (q.1.2, q.2 0 q.1.2) : History k (n + 1)),
            fun s i ↦ q.2 (s + if q.1.2 = i then 1 else 0) i)) ⁻¹' (T ×ˢ U))) =
      (ν.law q1.2) {r |
        (Fin.snoc q1.1 (q1.2, r) : History k (n + 1)) ∈ T} *
        (Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law) U := by
    intro q1
    have hPairFix : Measurable (fun r : ℝ ↦ (q1, r)) :=
      measurable_const.prodMk measurable_id
    have hSnocFix : Measurable (fun r : ℝ ↦
        (Fin.snoc q1.1 (q1.2, r) : History k (n + 1))) :=
      hSnocMap.comp hPairFix
    have hV : MeasurableSet {r |
        (Fin.snoc q1.1 (q1.2, r) : History k (n + 1)) ∈ T} :=
      hSnocFix hT
    have hSetEq : Prod.mk q1 ⁻¹' ((fun q :
        (History k n × Fin k) × (ℕ → Fin k → ℝ) ↦
        ((Fin.snoc q.1.1 (q.1.2, q.2 0 q.1.2) : History k (n + 1)),
          fun s i ↦ q.2 (s + if q.1.2 = i then 1 else 0) i)) ⁻¹' (T ×ˢ U)) =
        (fun x : ℕ → Fin k → ℝ ↦
          (x 0 q1.2, fun s i ↦ x (s + if q1.2 = i then 1 else 0) i)) ⁻¹'
          ({r | (Fin.snoc q1.1 (q1.2, r) : History k (n + 1)) ∈ T} ×ˢ U) := by
      ext x
      simp
    rw [hSetEq, ← Measure.map_apply (hPhi q1.2) (hV.prod hU)]
    rw [map_stack_shift ν q1.2]
    rw [Measure.prod_prod]
  have hSnocPre : MeasurableSet ((fun p : (History k n × Fin k) × ℝ ↦
      (Fin.snoc p.1.1 (p.1.2, p.2) : History k (n + 1))) ⁻¹' T) :=
    hSnocMap hT
  have hMeasRW : Measurable (fun q1 : History k n × Fin k ↦
      (ν.rewardKernel n q1) (Prod.mk q1 ⁻¹' ((fun p :
        (History k n × Fin k) × ℝ ↦
        (Fin.snoc p.1.1 (p.1.2, p.2) : History k (n + 1))) ⁻¹' T))) :=
    Kernel.measurable_kernel_prodMk_left hSnocPre
  have hMeasLaw : Measurable (fun q1 : History k n × Fin k ↦
      (ν.law q1.2) {r |
        (Fin.snoc q1.1 (q1.2, r) : History k (n + 1)) ∈ T}) := by
    have hEq : (fun q1 : History k n × Fin k ↦
        (ν.law q1.2) {r |
          (Fin.snoc q1.1 (q1.2, r) : History k (n + 1)) ∈ T}) =
        (fun q1 ↦ (ν.rewardKernel n q1) (Prod.mk q1 ⁻¹' ((fun p :
          (History k n × Fin k) × ℝ ↦
          (Fin.snoc p.1.1 (p.1.2, p.2) : History k (n + 1))) ⁻¹' T))) := by
      rfl
    rw [hEq]
    exact hMeasRW
  have hFunEq : (fun q1 : History k n × Fin k ↦
      (Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law)
        (Prod.mk q1 ⁻¹' ((fun q :
          (History k n × Fin k) × (ℕ → Fin k → ℝ) ↦
          ((Fin.snoc q.1.1 (q.1.2, q.2 0 q.1.2) : History k (n + 1)),
            fun s i ↦ q.2 (s + if q.1.2 = i then 1 else 0) i)) ⁻¹' (T ×ˢ U)))) =
      (fun q1 ↦ (ν.law q1.2) {r |
        (Fin.snoc q1.1 (q1.2, r) : History k (n + 1)) ∈ T} *
        (Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law) U) :=
    funext hFib
  rw [hFunEq, lintegral_mul_const _ hMeasLaw]
  have hMapEq : (ρ ⊗ₘ ν.rewardKernel n).map
      (fun p : (History k n × Fin k) × ℝ ↦
        (Fin.snoc p.1.1 (p.1.2, p.2) : History k (n + 1))) T =
      ∫⁻ q1, (ν.law q1.2) {r |
        (Fin.snoc q1.1 (q1.2, r) : History k (n + 1)) ∈ T} ∂ρ := by
    rw [Measure.map_apply hSnocMap hT]
    rw [Measure.compProd_apply (hSnocMap hT)]
    apply lintegral_congr
    intro q1
    rfl
  rw [hMapEq]

private theorem bridge_s3_measurable_history_unused {n : ℕ} :
    Measurable (fun p : (ℕ → Fin k → ℝ) × History k n ↦
      (p.2, fun s i ↦ p.1 (s + pullCount i p.2) i)) := by
  refine Measurable.prodMk measurable_snd ?_
  apply Measurable.of_eval
  intro s
  apply Measurable.of_eval
  intro i
  have hpc : Measurable
      (fun p : (ℕ → Fin k → ℝ) × History k n ↦ pullCount i p.2) :=
    (measurable_pullCount i).comp measurable_snd
  have hadd : Measurable
      (fun p : (ℕ → Fin k → ℝ) × History k n ↦ s + pullCount i p.2) :=
    measurable_const.add hpc
  have hinner : Measurable (fun p : (ℕ → Fin k → ℝ) × History k n ↦
      (p.1, (s + pullCount i p.2, i))) :=
    Measurable.prodMk measurable_fst (Measurable.prodMk hadd measurable_const)
  exact measurable_stack_eval.comp hinner

private theorem bridge_s3_measurable_pullCount_joint {n : ℕ} :
    Measurable (fun p : Fin k × History k n ↦ pullCount p.1 p.2) := by
  have hsum : (fun p : Fin k × History k n ↦ pullCount p.1 p.2) =
      fun p ↦ ∑ t, (if (p.2 t).1 = p.1 then 1 else 0 : ℕ) := by
    funext p
    obtain ⟨i, h⟩ := p
    exact pullCount_eq_sum i h
  rw [hsum]
  apply Finset.measurable_sum
  intro t _
  refine Measurable.ite ?_ measurable_const measurable_const
  have h1 : Measurable (fun h : History k n ↦ (h t).1) :=
    measurable_fst.comp (measurable_pi_apply t)
  have hf : Measurable (fun p : Fin k × History k n ↦ (p.2 t).1) :=
    h1.comp measurable_snd
  exact measurableSet_eq_fun hf measurable_fst

/- **The unused rewards of the reward-stack model.** Fix a stochastic `k`-armed bandit
`ν = (P_1, …, P_k)`, a policy `π` and a horizon `n`. In the reward-stack model, after the `n`
rounds `(A_1, X_1, …, A_n, X_n)`, arm `i` has been pulled `T_i(n)` times, and its unused rewards
are the entries `X_{T_i(n)+1, i}, X_{T_i(n)+2, i}, …` of its stack. Then the history and the
unused rewards are independent, the history has the canonical law `ℙ_{ν,π}` and the unused
rewards have the law of the stacks, the product `⨂_{s ≥ 1} ⨂_{i=1}^k P_i`. In Lean, positions,
arms and rounds are counted from `0`: the unused stack of a stack `x` after a history `h` is
`fun s i ↦ x (s + pullCount i h) i`. -/
theorem map_history_unused_rewardStackLaw (n : ℕ) :
    (rewardStackLaw ν π n).map (fun p ↦ (p.2, fun s i ↦ p.1 (s + pullCount i p.2) i)) =
      (canonicalLaw ν π n).prod (Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law) := by
  induction n with
  | zero =>
    have hpc0 : ∀ i : Fin k, pullCount i (default : History k 0) = 0 := by
      intro i
      have hle := pullCount_le i (default : History k 0)
      omega
    have hg : Measurable (fun x : ℕ → Fin k → ℝ ↦ (x, (default : History k 0))) :=
      Measurable.prodMk measurable_id measurable_const
    have hF0 : Measurable (fun p : (ℕ → Fin k → ℝ) × History k 0 ↦
        (p.2, fun s i ↦ p.1 (s + pullCount i p.2) i)) :=
      bridge_s3_measurable_history_unused
    have hfun : (fun p : (ℕ → Fin k → ℝ) × History k 0 ↦
        (p.2, fun s i ↦ p.1 (s + pullCount i p.2) i)) ∘
        (fun x : ℕ → Fin k → ℝ ↦ (x, (default : History k 0))) =
        Prod.mk (default : History k 0) := by
      funext x
      apply Prod.ext rfl
      funext s i
      change x (s + pullCount i (default : History k 0)) i = x s i
      rw [hpc0 i, Nat.add_zero]
    rw [rewardStackLaw_zero, canonicalLaw_zero, Measure.dirac_prod,
      Measure.map_map hF0 hg, hfun]
  | succ n ih =>
    have hS : Measurable (fun p : (ℕ → Fin k → ℝ) × History k n ↦
        fun s i ↦ p.1 (s + pullCount i p.2) i) :=
      measurable_snd.comp bridge_s3_measurable_history_unused
    have hTmap := map_compProd_prodMkLeft_eq_prod (rewardStackLaw ν π n)
      (π.kernel n) hS (canonicalLaw ν π n)
      (Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law) ih
    have hGmap := map_snoc_stack_shift_prod ν n
      ((canonicalLaw ν π n) ⊗ₘ (π.kernel n))
    have hF : Measurable (fun p : (ℕ → Fin k → ℝ) × History k (n + 1) ↦
        (p.2, fun s i ↦ p.1 (s + pullCount i p.2) i)) :=
      bridge_s3_measurable_history_unused
    have hstep : Measurable (fun p : ((ℕ → Fin k → ℝ) × History k n) × Fin k ↦
        (p.1.1, (Fin.snoc p.1.2 (p.2, p.1.1 (pullCount p.2 p.1.2) p.2) :
          History k (n + 1)))) := by
      refine Measurable.prodMk (measurable_fst.comp measurable_fst) ?_
      have harg : Measurable (fun p : ((ℕ → Fin k → ℝ) × History k n) × Fin k ↦
          ((p.1.2, p.2), p.1.1 (pullCount p.2 p.1.2) p.2)) := by
        refine Measurable.prodMk
          (Measurable.prodMk (measurable_snd.comp measurable_fst) measurable_snd)
          ?_
        have hpull : Measurable
            (fun p : ((ℕ → Fin k → ℝ) × History k n) × Fin k ↦
              pullCount p.2 p.1.2) :=
          bridge_s3_measurable_pullCount_joint.comp
            (Measurable.prodMk measurable_snd
              (measurable_snd.comp measurable_fst))
        have hidx : Measurable (fun p : ((ℕ → Fin k → ℝ) × History k n) × Fin k ↦
            (p.1.1, (pullCount p.2 p.1.2, p.2))) :=
          Measurable.prodMk (measurable_fst.comp measurable_fst)
            (Measurable.prodMk hpull measurable_snd)
        exact measurable_stack_eval.comp hidx
      exact (History.measurable_snoc n).comp harg
    have hGT : (fun p : (ℕ → Fin k → ℝ) × History k (n + 1) ↦
        (p.2, fun s i ↦ p.1 (s + pullCount i p.2) i)) ∘
        (fun p : ((ℕ → Fin k → ℝ) × History k n) × Fin k ↦
          (p.1.1, (Fin.snoc p.1.2 (p.2, p.1.1 (pullCount p.2 p.1.2) p.2) :
            History k (n + 1)))) =
        (fun q : (History k n × Fin k) × (ℕ → Fin k → ℝ) ↦
          ((Fin.snoc q.1.1 (q.1.2, q.2 0 q.1.2) : History k (n + 1)),
            fun s i ↦ q.2 (s + if q.1.2 = i then 1 else 0) i)) ∘
        (fun q : ((ℕ → Fin k → ℝ) × History k n) × Fin k ↦ ((q.1.2, q.2),
          (fun p : (ℕ → Fin k → ℝ) × History k n ↦
            fun s i ↦ p.1 (s + pullCount i p.2) i) q.1)) := by
      funext q
      obtain ⟨⟨x, h⟩, a⟩ := q
      have hps : ∀ i : Fin k, pullCount i
          (Fin.snoc h (a, x (pullCount a h) a) : History k (n + 1)) =
          pullCount i h + (if a = i then 1 else 0) :=
        fun i ↦ pullCount_snoc i h a _
      apply Prod.ext
      · change (Fin.snoc h (a, x (pullCount a h) a) : History k (n + 1)) =
          (Fin.snoc h (a, x (0 + pullCount a h) a) : History k (n + 1))
        rw [Nat.zero_add]
      · funext s i
        change x (s + pullCount i (Fin.snoc h (a, x (pullCount a h) a) :
          History k (n + 1))) i =
          x ((s + (if a = i then 1 else 0)) + pullCount i h) i
        have hidx : s + (pullCount i h + (if a = i then 1 else 0)) =
            (s + (if a = i then 1 else 0)) + pullCount i h := by omega
        rw [hps i, hidx]
    have hG : Measurable (fun q : (History k n × Fin k) × (ℕ → Fin k → ℝ) ↦
        ((Fin.snoc q.1.1 (q.1.2, q.2 0 q.1.2) : History k (n + 1)),
          fun s i ↦ q.2 (s + if q.1.2 = i then 1 else 0) i)) := by
      refine Measurable.prodMk ?_ ?_
      · have harg : Measurable (fun q : (History k n × Fin k) × (ℕ → Fin k → ℝ) ↦
            ((q.1.1, q.1.2), q.2 0 q.1.2)) := by
          refine Measurable.prodMk ?_ ?_
          · exact Measurable.prodMk (measurable_fst.comp measurable_fst)
              (measurable_snd.comp measurable_fst)
          · have hidx : Measurable
                (fun q : (History k n × Fin k) × (ℕ → Fin k → ℝ) ↦
                  (q.2, (0, q.1.2))) :=
              Measurable.prodMk measurable_snd (Measurable.prodMk measurable_const
                (measurable_snd.comp measurable_fst))
            exact measurable_stack_eval.comp hidx
        exact (History.measurable_snoc n).comp harg
      · apply Measurable.of_eval
        intro s
        apply Measurable.of_eval
        intro i
        have hif : Measurable (fun q : (History k n × Fin k) × (ℕ → Fin k → ℝ) ↦
            (if q.1.2 = i then 1 else 0 : ℕ)) := by
          refine Measurable.ite ?_ measurable_const measurable_const
          exact measurableSet_eq_fun (measurable_snd.comp measurable_fst)
            measurable_const
        have hadd : Measurable (fun q : (History k n × Fin k) × (ℕ → Fin k → ℝ) ↦
            s + if q.1.2 = i then 1 else 0) :=
          measurable_const.add hif
        have hidx : Measurable (fun q : (History k n × Fin k) × (ℕ → Fin k → ℝ) ↦
            (q.2, (s + if q.1.2 = i then 1 else 0, i))) :=
          Measurable.prodMk measurable_snd (Measurable.prodMk hadd measurable_const)
        exact measurable_stack_eval.comp hidx
    have hT : Measurable (fun q : ((ℕ → Fin k → ℝ) × History k n) × Fin k ↦
        ((q.1.2, q.2), (fun p : (ℕ → Fin k → ℝ) × History k n ↦
          fun s i ↦ p.1 (s + pullCount i p.2) i) q.1)) := by
      refine Measurable.prodMk
        (Measurable.prodMk (measurable_snd.comp measurable_fst) measurable_snd)
        (hS.comp measurable_fst)
    rw [rewardStackLaw_succ, Measure.map_map hF hstep, hGT,
      ← Measure.map_map hG hT, hTmap, hGmap, ← canonicalLaw_succ]

/-- **Equality in law of the reward-stack and canonical bandit models** (Lattimore and
Szepesvári, Section 4.6 and Exercise 4.4). Fix a stochastic `k`-armed bandit
`ν = (P_1, …, P_k)`, a policy `π` and a horizon `n`. In the reward-stack model, where the rewards
of each arm are read in turn from a stack of independent rewards with the arm's law drawn before
the first round, the history `(A_1, X_1, …, A_n, X_n)` has the canonical law `ℙ_{ν,π}`. This
holds in particular for a deterministic policy, whose kernels are point masses
`π.kernel t = Kernel.deterministic (f t) _` at measurable functions `f t` of the history, the
source's model. -/
theorem map_snd_rewardStackLaw (n : ℕ) :
    (rewardStackLaw ν π n).map Prod.snd = canonicalLaw ν π n := by
  have h : Prod.snd = Prod.fst ∘ (fun p : (ℕ → Fin k → ℝ) × History k n ↦
      (p.2, fun s i ↦ p.1 (s + pullCount i p.2) i)) := rfl
  rw [h, ← Measure.map_map measurable_fst bridge_s3_measurable_history_unused,
    map_history_unused_rewardStackLaw]
  exact MeasureTheory.measurePreserving_fst.map_eq

end Cslib.MachineLearning.Bandit

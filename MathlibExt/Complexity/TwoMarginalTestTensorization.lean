/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

@[expose] public section

universe u

namespace MathlibExt.Complexity
open MeasureTheory Set Function

private lemma split {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} (h : (Fin (n + 1) → Ω) → ℝ) (hm : Measurable h) (hb : ∀ x, |h x| ≤ 1) :
    (∫ x,h x ∂Measure.pi (fun _ => μ))=
      ∫ t, ∫ y : Fin n → Ω,h (Fin.cons t y) ∂Measure.pi (fun _ => μ) ∂μ := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Ω) 0
  have eq (t : Ω) (y : Fin n → Ω) : e.symm (t,y)=Fin.cons t y := by
    simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]
  rw [← ((measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm).integral_comp']
  change (∫ z,h (e.symm z) ∂μ.prod (Measure.pi fun _ => μ))=_
  rw [integral_prod]; · simp_rw [eq]
  exact Integrable.of_bound (hm.comp e.symm.measurable).aestronglyMeasurable 1
    (ae_of_all _ fun z => hb _)

/-- **A two-marginal test inequality passes from one coordinate to every product length.**
Each draw gives an arbitrarily coupled pair of symbols through two measurable observations
of a common probability space. Fix a measurable real kernel sending $[0,1]^2$ into $[0,1]$.
Suppose its expected value on any pair of $[0,1]$-valued measurable scores is bounded by
the kernel at their separate means. The same inequality holds for scores on words of any
finite length when the coordinate pairs are sampled independently from the same law.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 11.27, p. 376, which asks for tensorization of the two-function
Borell inequality from the one-coordinate case, relying on the product structure of the
correlated pairs. The transfer for bounded measurable kernels on arbitrary probability couplings
is proved here; a one-coordinate Borell inequality is not assumed as a universal fact. -/
theorem two_marginal_test_tensorization {Ω A B : Type u} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace B] (μ : Measure Ω) [IsProbabilityMeasure μ] (u : Ω → A) (v : Ω → B)
    (hu : Measurable u) (hv : Measurable v) (K : ℝ → ℝ → ℝ) (hm : Measurable (uncurry K))
    (rangeK : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, K a b ∈ Icc (0 : ℝ) 1)
    (one : ∀ (f : A → ℝ) (g : B → ℝ), Measurable f → Measurable g →
      (∀ x, f x ∈ Icc (0 : ℝ) 1) → (∀ y, g y ∈ Icc (0 : ℝ) 1) →
      (∫ t, K (f (u t)) (g (v t)) ∂μ) ≤ K (∫ t, f (u t) ∂μ) (∫ t, g (v t) ∂μ)) :
    ∀ n : ℕ, ∀ (f : (Fin n → A) → ℝ) (g : (Fin n → B) → ℝ), Measurable f → Measurable g →
      (∀ x, f x ∈ Icc (0 : ℝ) 1) → (∀ y, g y ∈ Icc (0 : ℝ) 1) →
      let ν := Measure.pi (fun _ : Fin n => μ)
      (∫ t,K (f (u ∘ t)) (g (v ∘ t)) ∂ν) ≤ K (∫ t,f (u ∘ t) ∂ν) (∫ t,g (v ∘ t) ∂ν) := by
  intro n; induction n with
  | zero =>
    intro f g hf hg fb gb ν
    have eu (t : Fin 0 → Ω) : u ∘ t=Fin.elim0 := Subsingleton.elim ..
    have ev (t : Fin 0 → Ω) : v ∘ t=Fin.elim0 := Subsingleton.elim ..
    simp_rw [eu,ev]; simp [ν]
  | succ n ih =>
    intro f g hf hg fb gb ν
    let η := Measure.pi fun _ : Fin n => μ
    have lift {C : Type u} [MeasurableSpace C] (l : Ω → C) (hl : Measurable l) (m : ℕ) :
        Measurable (fun t : Fin m → Ω => l ∘ t) :=
      measurable_pi_iff.mpr fun i => hl.comp (measurable_pi_apply i)
    have cons {C : Type u} [MeasurableSpace C] :
        Measurable (fun z : C × (Fin n → C) => Fin.cons (α := fun _ => C) z.1 z.2) := by
      apply measurable_pi_iff.mpr; intro i; refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [Fin.cons_zero] using
          (measurable_fst : Measurable (Prod.fst : C × (Fin n → C) → C))
      · simpa only [Fin.cons_succ,Function.comp_def] using
          (measurable_pi_apply j).comp (measurable_snd : Measurable
            (Prod.snd : C × (Fin n → C) → _))
    let F a := ∫ t,f (Fin.cons a (u ∘ t)) ∂η; let G b := ∫ t,g (Fin.cons b (v ∘ t)) ∂η
    have sec {C : Type u} [MeasurableSpace C] (l : Ω → C) (hl : Measurable l)
        (H : (Fin (n+1) → C) → ℝ) (hm : Measurable H) :
        Measurable (fun a => ∫ t,H (Fin.cons a (l ∘ t)) ∂η) := by
      have m : Measurable (fun z : C × (Fin n → Ω) => H (Fin.cons z.1 (l ∘ z.2))) :=
        hm.comp (cons.comp (measurable_fst.prodMk ((lift l hl n).comp measurable_snd)))
      exact m.stronglyMeasurable.integral_prod_right' (ν := η) |>.measurable
    have bnd {f : (Fin n → Ω) → ℝ} (h : ∀ t, f t∈Icc (0 : ℝ) 1) : (∫ t,f t ∂η)∈Icc (0 : ℝ) 1 :=
      by
        refine ⟨integral_nonneg (fun t => (h t).1),?_⟩
        have upper := integral_mono_of_nonneg (μ := η) (ae_of_all _ (fun t => (h t).1))
          (integrable_const (μ := η) (1:ℝ)) (ae_of_all _ (fun t => (h t).2))
        simpa [η] using upper
    have abs1 {z : ℝ} (h : z∈Icc (0 : ℝ) 1) : |z|≤1 := by rw [abs_of_nonneg h.1]; exact h.2
    have hF := sec u hu f hf; have hG := sec v hv g hg
    have bF a := bnd (fun t => fb (Fin.cons a (u ∘ t)))
    have bG b := bnd (fun t => gb (Fin.cons b (v ∘ t)))
    have single := one F G hF hG bF bG
    have comp {C : Type u} (l : Ω → C) t (y : Fin n → Ω) :
        l ∘ Fin.cons t y=Fin.cons (l t) (l ∘ y) := by
      funext i; refine Fin.cases rfl (fun _ => rfl) i
    dsimp only [ν]; rw [split μ (fun t : Fin (n+1) → Ω => K (f (u ∘ t)) (g (v ∘ t)))
      (hm.comp ((hf.comp (lift u hu _)).prodMk (hg.comp (lift v hv _))))
      (fun t => abs1 (rangeK _ (fb _) _ (gb _))),
      split μ (fun t : Fin (n+1) → Ω => f (u ∘ t)) (hf.comp (lift u hu _)) (fun t => abs1 (fb _)),
      split μ (fun t : Fin (n+1) → Ω => g (v ∘ t)) (hg.comp (lift v hv _)) (fun t => abs1 (gb _))]
    simp_rw [comp]; apply le_trans _ single
    apply integral_mono_of_nonneg
    · exact ae_of_all _ fun t => integral_nonneg fun y => (rangeK _ (fb _) _ (gb _)).1
    · exact Integrable.of_bound (hm.comp ((hF.comp hu).prodMk (hG.comp hv))).aestronglyMeasurable 1
        (ae_of_all _ fun t => abs1 (rangeK _ (bF _) _ (bG _)))
    · apply ae_of_all; intro t
      exact ih (fun y => f (Fin.cons (u t) y)) (fun y => g (Fin.cons (v t) y))
        (hf.comp (cons.comp (measurable_const.prodMk measurable_id)))
        (hg.comp (cons.comp (measurable_const.prodMk measurable_id)))
        (fun y => fb _) (fun y => gb _)

end MathlibExt.Complexity

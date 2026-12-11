/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open MeasureTheory Set Function

private lemma slices {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (μ : Measure Ω) (ν : Measure T)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {s : Set (Ω × T)} (hs : MeasurableSet s) :
    (μ.prod ν).real s=∫ x,ν.real {y | (x,y)∈s} ∂μ := by
  rw [← integral_indicator_one hs,integral_prod]; swap
  · exact (integrable_const (1:ℝ)).indicator hs
  apply integral_congr_ae; apply ae_of_all; intro x
  have e : (fun y => s.indicator (1 : (Ω × T) → ℝ) (x,y))=({y | (x,y)∈s} : Set T).indicator 1 := by
    funext y; by_cases h : (x,y)∈s <;> simp [Set.indicator,h]
  change (∫ y,s.indicator (1 : (Ω × T) → ℝ) (x,y) ∂ν)=_
  rw [e]; exact integral_indicator_one (s := {y | (x,y)∈s}) (measurable_prodMk_left hs)

/-- **Two-set bounds on subgraphs give two-function bounds through one extra rank pair.**
A base draw supplies coupled observations $u,v$. Independently draw ranks $s,t$ with
uniform $[0,1]$ margins and joint lower-tail function $K$. For measurable scores $f(u)$
and $g(v)$ in $[0,1]$, the subgraph events $s\le f(u)$ and $t\le g(v)$ have probabilities
$\mathbb E f$ and $\mathbb E g$, and their joint mass is $\mathbb E K(f,g)$. Thus a bound by
$K$ of the marginal masses for all lifted event pairs implies the analogous score inequality.
No Gaussian extremal inequality is assumed without being made a hypothesis.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 11.26(b), p. 375, which asks how the two-set Gaussian
inequality in one more dimension gives the two-function version. The reduction is proved here
for arbitrary base couplings and any independent auxiliary pair with uniform ranks, using its
actual joint distribution function. -/
theorem copula_subgraph_lift {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace B] (μ : Measure Ω) [IsProbabilityMeasure μ] (u : Ω → A) (v : Ω → B)
    (hu : Measurable u) (hv : Measurable v) (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    (left : ∀ a ∈ Icc (0 : ℝ) 1, ν.real {z | z.1 ≤ a} = a)
    (right : ∀ b ∈ Icc (0 : ℝ) 1, ν.real {z | z.2 ≤ b} = b) :
    let K := fun a b => ν.real {z | z.1 ≤ a ∧ z.2 ≤ b}
    let L := fun (s : Set (A × ℝ)) => {z : Ω × (ℝ × ℝ) | (u z.1,z.2.1) ∈ s}
    let R := fun (s : Set (B × ℝ)) => {z : Ω × (ℝ × ℝ) | (v z.1,z.2.2) ∈ s}
    ∀ (f : A → ℝ) (g : B → ℝ), Measurable f → Measurable g →
      (∀ a, f a ∈ Icc (0 : ℝ) 1) → (∀ b, g b ∈ Icc (0 : ℝ) 1) →
      let s := {z : A × ℝ | z.2 ≤ f z.1}; let t := {z : B × ℝ | z.2 ≤ g z.1}
      (μ.prod ν).real (L s) = (∫ x, f (u x) ∂μ) ∧ (μ.prod ν).real (R t) = (∫ x, g (v x) ∂μ) ∧
        (μ.prod ν).real (L s ∩ R t) = (∫ x, K (f (u x)) (g (v x)) ∂μ) ∧
        ((∀ S T, MeasurableSet S → MeasurableSet T → (μ.prod ν).real (L S ∩ R T) ≤
          K ((μ.prod ν).real (L S)) ((μ.prod ν).real (R T))) →
          (∫ x, K (f (u x)) (g (v x)) ∂μ) ≤ K (∫ x, f (u x) ∂μ) (∫ x, g (v x) ∂μ)) := by
  intro K L R f g hf hg fb gb s t
  have hs : MeasurableSet s := measurableSet_le measurable_snd (hf.comp measurable_fst)
  have ht : MeasurableSet t := measurableSet_le measurable_snd (hg.comp measurable_fst)
  have ls : MeasurableSet (L s) :=
    (hu.comp measurable_fst |>.prodMk (measurable_fst.comp measurable_snd)) hs
  have rt : MeasurableSet (R t) :=
    (hv.comp measurable_fst |>.prodMk (measurable_snd.comp measurable_snd)) ht
  have fl : (μ.prod ν).real (L s)=∫ x,f (u x) ∂μ := by
    rw [slices μ ν ls]; exact integral_congr_ae (ae_of_all _ fun x => left _ (fb (u x)))
  have gr : (μ.prod ν).real (R t)=∫ x,g (v x) ∂μ := by
    rw [slices μ ν rt]; exact integral_congr_ae (ae_of_all _ fun x => right _ (gb (v x)))
  have both : (μ.prod ν).real (L s ∩ R t)=∫ x,K (f (u x)) (g (v x)) ∂μ := slices μ ν (ls.inter rt)
  exact ⟨fl,gr,both,fun hyp => by simpa only [← both, ← fl, ← gr] using hyp s t hs ht⟩

end MathlibExt.Complexity

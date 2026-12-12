/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.EntropyReduction

namespace InformationTheory
open Finset Set
open scoped ENNReal

/-- **Support components give the highest entropy of an exactly shared deterministic label.**
For a finite joint law, connect two left letters if they share a positive-mass right neighbor;
identify letters along chains of these connections. Every right letter is assumed to occur.
The resulting component is readable from either observation. A pair of local labels agreeing
on the support must factor through this component. Its entropy in bits is also the maximum
when the allowed disagreement probability is strictly below the smallest positive atom. For
an everywhere positive joint mass the maximum is zero.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part III, Exercise III.33, p. 338, asks for zero Gács–Körner common
information at full support. The single-observation support-component optimum and its
atom-size error threshold are derived here; the asymptotic vanishing-error claim is not made.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem support_component_common_entropy {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty Y] (p : PMF (X × Y)) (cover : ∀ y, ∃ x, p (x, y) ≠ 0)
    (τ : ℝ≥0∞) (ht : 0 < τ) (hmin : ∀ z, p z ≠ 0 → τ ≤ p z) :
    let rel := fun x x' : X => ∃ y, p (x, y) ≠ 0 ∧ p (x', y) ≠ 0
    let K := Quot rel
    let _ : Fintype K := Fintype.ofFinite _
    let L : X → K := Quot.mk rel
    let R := fun y => L (Classical.choose (cover y))
    let src := p.map Prod.fst
    let H := shannonEntropy (src.map L)
    (∀ x y, p (x, y) ≠ 0 → L x = R y) ∧
      (∀ (m : ℕ) (f : X → Fin m) (g : Y → Fin m),
        (∀ x y, p (x, y) ≠ 0 → f x = g y) ↔ ∃ h : K → Fin m, f = h ∘ L ∧ g = h ∘ R) ∧
      IsGreatest {z : ℝ | ∃ (m : ℕ) (f : X → Fin m) (g : Y → Fin m),
        (∑ xy : X × Y, if f xy.1 = g xy.2 then 0 else p xy) < τ ∧
        shannonEntropy (src.map f) = z} H ∧ ((∀ xy, p xy ≠ 0) → H = 0) := by
  classical
  intro rel K _ L R src H
  have hit (x y) (h : p (x, y) ≠ 0) : L x = R y := Quot.sound ⟨y,h,Classical.choose_spec (cover y)⟩
  have factors (m : ℕ) (f : X → Fin m) (g : Y → Fin m) :
      (∀ x y, p (x, y) ≠ 0 → f x = g y) ↔ ∃ h : K → Fin m, f = h ∘ L ∧ g = h ∘ R := by
    constructor
    · intro agree
      let h : K → Fin m := Quot.lift f (fun _ _ ⟨y,a,b⟩ => (agree _ y a).trans (agree _ y b).symm)
      refine ⟨h,rfl,?_⟩;funext y;exact (agree _ y (Classical.choose_spec (cover y))).symm
    · rintro ⟨h,rfl,rfl⟩ x y hxy;exact congrArg h (hit x y hxy)
  refine ⟨hit,factors,⟨?_,?_⟩,?_⟩
  · let e := Fintype.equivFin K
    refine ⟨_,e ∘ L,e ∘ R,?_,?_⟩
    · have hzero (z : X × Y) : (if e (L z.1)=e (R z.2) then 0 else p z)=0 := by
        by_cases h : p z=0
        · simp [h]
        · rw [ite_eq_left (congrArg e (hit z.1 z.2 h))]
      change (∑ z : X × Y, if e (L z.1)=e (R z.2) then 0 else p z)<τ
      simpa only [hzero,sum_const_zero] using ht
    · rw [← PMF.map_comp];exact shannonEntropy_map_equiv _ e
  · rintro z ⟨m,f,g,err,rfl⟩
    have agree (x y) (hp : p (x, y) ≠ 0) : f x = g y := by
      by_contra hn
      have low := single_le_sum (s := univ) (f := fun xy : X × Y =>
        if f xy.1=g xy.2 then (0:ℝ≥0∞) else p xy) (fun _ _ => zero_le) (mem_univ (x,y))
      simp only [ite_eq_right hn] at low
      exact (not_lt_of_ge ((hmin _ hp).trans low)) err
    obtain ⟨h,ef,_⟩ := (factors m f g).mp agree;rw [ef,← PMF.map_comp]
    exact shannonEntropy_map_le _ h
  · intro full
    let c := R (Classical.choice ‹Nonempty Y›)
    have eq : L = Function.const X c := funext fun x => hit _ _ (full _)
    change shannonEntropy (src.map L)=0;rw [eq,shannonEntropy_map_const]

end InformationTheory

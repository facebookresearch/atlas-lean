/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **Stride two adds nothing to a unit-stride triple histogram, but stride three identifies.**
Let a permutation advance the label of a finite alphabet. From three independent draws
of a positive law, keep the triple when each next label advances by the chosen stride,
and report its first label. If two laws agree on this conditional histogram for stride
one, their density ratio is unchanged by three advances. Their stride-two histograms
then agree automatically. Agreement for strides one and three instead determines the
whole law. The probabilities of keeping the triples need not be observed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.30, p. 39, considers permutation actions on inputs. Comparing
acceptance-conditioned triple histograms along three strides of a fixed finite permutation is
proved here. -/
theorem triple_stride_aliases {I : Type*} [Fintype I] [Nonempty I] (σ : Equiv.Perm I)
    (p q : I → ℝ) (pp : ∀ i, 0 < p i) (pq : ∀ i, 0 < q i) (sp : ∑ i, p i = 1)
    (sq : ∑ i, q i = 1) :
    let W := fun (w : I → ℝ) (d : I → I) i => w i*w (d i)*w (d (d i))
    let Z := fun w d => ∑ i,W w d i
    let H := fun w d i => W w d i/Z w d
    let d := fun i => σ (σ i); let e := fun i => σ (σ (σ i)); let r := fun i => q i/p i
    (H p σ=H q σ ↔ ∃ c : ℝ,∀ i,r i*r (σ i)*r (d i)=c) ∧
      (H p σ=H q σ → (∀ i,r (e i)=r i) ∧ H p d=H q d) ∧
      ((H p σ=H q σ ∧ H p e=H q e) ↔ p=q) := by
  classical
  intro W Z H d e r
  have nz w (pw : ∀ i,0<w i) d : 0<Z w d :=
    sum_pos (fun i _ => mul_pos (mul_pos (pw i) (pw (d i))) (pw (d (d i)))) univ_nonempty
  have pr i : 0<r i := div_pos (pq i) (pp i)
  have changeD (f : I → I) i : W q f i=W p f i*(r i*r (f i)*r (f (f i))) := by
    dsimp only [W,r]; field_simp [(pp i).ne',(pp (f i)).ne',(pp (f (f i))).ne']
  have equiv (f : I → I) : H p f=H q f ↔ ∃ c : ℝ,∀ i,r i*r (f i)*r (f (f i))=c := by
    constructor
    · intro eq; refine ⟨Z q f/Z p f,fun i => ?_⟩
      have z := (div_eq_div_iff (nz _ pp _).ne' (nz _ pq _).ne').mp (congrFun eq i)
      rw [changeD f i] at z; apply (eq_div_iff (nz _ pp _).ne').mpr
      have nw : 0<W p f i := mul_pos (mul_pos (pp i) (pp (f i))) (pp (f (f i)))
      apply mul_left_cancel₀ nw.ne'; linear_combination -z
    · rintro ⟨c,eq⟩; have ratio i : W q f i=W p f i*c := by rw [changeD,eq]
      have norm : Z q f=Z p f*c := by dsimp only [Z]; simp_rw [ratio,←sum_mul]
      funext i; apply (div_eq_div_iff (nz _ pp _).ne' (nz _ pq _).ne').mpr
      rw [norm,ratio]; ring
  have step (z : H p σ=H q σ) : (∀ i,r (e i)=r i) ∧ H p d=H q d := by
    obtain ⟨c,con⟩ := (equiv σ).mp z
    have inv i : r (e i)=r i := by
      apply mul_left_cancel₀ (mul_pos (pr (σ i)) (pr (σ (σ i)))).ne'
      dsimp only [e]; linear_combination con (σ i)-con i
    refine ⟨inv,(equiv d).mpr ⟨c,fun i => ?_⟩⟩
    change r i*r (d i)*r (e (σ i))=c; rw [inv]; dsimp only [d]; linear_combination con i
  refine ⟨equiv σ,step,⟨?_,?_⟩⟩
  · rintro ⟨one,three⟩; obtain ⟨c,all⟩ := (equiv e).mp three; have inv := (step one).1
    have cube i : (r i)^3=c := by have z := all i; rw [inv,inv,inv] at z; linear_combination z
    let j : I := Classical.choice inferInstance
    have flat i : r i=r j := by
      have t := (cube i).trans (cube j).symm
      have pos : 0<(r i)^2+r i*r j+(r j)^2 := by have := pr i; have := pr j; positivity
      apply mul_right_cancel₀ pos.ne'; linear_combination t
    have v i : q i=r j*p i := (eq_div_iff (pp i).ne').mp (flat i).symm |>.symm
    have sum := sq; simp_rw [v,←mul_sum,sp,mul_one] at sum
    funext i; rw [v,sum,one_mul]
  · rintro rfl; exact ⟨rfl,rfl⟩

end MathlibExt.Probability

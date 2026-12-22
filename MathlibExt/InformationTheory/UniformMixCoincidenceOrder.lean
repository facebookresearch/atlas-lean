/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

namespace InformationTheory
open Set

/-- **Uniform mixing and coincidence selection can commute at one nonzero two-tier contrast.**
Measure category masses relative to the uniform mass. Mix with uniform retaining a fraction
$0<r<1$ of signal, or square the masses and renormalize to report the first of two iid
labels conditioned on agreement. Compare the two orders using the same $r$. Three distinct
positive mass levels distinguish the orders, even with unknown positive second-moment
normalizations. In a two-tier law the upper tier occupies a fraction $0<p<1$ of sites.
For contrast $0<d<1/p$ the levels are $1+(1-p)d$ and $1-pd$, of mean one across sites.
There is a nonuniform commutation point exactly when the upper tier is in the minority.
Then the contrast is unique: mixing first gives a smaller output gap below it and a larger
one above it. For a two-tier normalized output, its gap determines the whole law.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise II.2, p. 265, considers a mixture of finitely many sources.
Proved here: the tier-count obstruction and the unique indistinguishable minority contrast.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem uniform_mix_coincidence_order (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
    (∀ x y z S T : ℝ,0<x → x<y → y<z → 0<S → 0<T →
      ¬∀ u∈({x,y,z} : Set ℝ),(1-r+r*u)^2/T=1-r+r*u^2/S) ∧
    ∀ p∈Ioo (0:ℝ) 1,let hi := fun d : ℝ => 1+(1-p)*d; let lo := fun d : ℝ => 1-p*d
      let V := fun d : ℝ => p*(1-p)*d^2
      let before := fun d => ((1-r+r*hi d)^2-(1-r+r*lo d)^2)/(1+r^2*V d)
      let after := fun d => r*((hi d)^2-(lo d)^2)/(1+V d)
      ((∃ d∈Ioo 0 (1/p),before d=after d) ↔ p<1/2) ∧
        (p<1/2 → ∃ t∈Ioo 0 (1/p),∀ d∈Ioo 0 (1/p),
          (before d=after d ↔ d=t) ∧ (before d<after d ↔ d<t) ∧ (after d<before d ↔ t<d)) := by
  obtain ⟨rp,ru⟩ := hr; constructor
  · intro x y z S T _ xy yz Sp Tp all
    have eq u (h : u∈({x,y,z} : Set ℝ)) : S*(1-r+r*u)^2=T*(S*(1-r)+r*u^2) := by
      have k := all u h; field_simp [Sp.ne',Tp.ne'] at k; linear_combination k
    have e1 := eq x (by simp); have e2 := eq y (by simp); have e3 := eq z (by simp)
    have a : (S*r^2-T*r)*(x+y)+2*S*r*(1-r)=0 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr xy.ne)
      linear_combination e1-e2
    have b : (S*r^2-T*r)*(y+z)+2*S*r*(1-r)=0 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr yz.ne)
      linear_combination e2-e3
    have v : (S*r^2-T*r)*(x-z)=0 := by linear_combination a-b
    have zero := (mul_eq_zero.mp v).resolve_right (sub_ne_zero.mpr (xy.trans yz).ne)
    rw [zero,zero_mul,zero_add] at a; nlinarith only [a,mul_pos (mul_pos Sp rp) (sub_pos.mpr ru)]
  · intro p hp hi lo V before after; obtain ⟨pp,pu⟩ := hp
    let c := p*(1-p); let h := 1-2*p
    let Z := fun d : ℝ => c*d*(2+2*r+r*h*d)-h
    have cp : 0<c := mul_pos pp (sub_pos.mpr pu)
    have signs d (di : d∈Ioo (0:ℝ) (1/p)) :
        (before d=after d ↔ Z d=0) ∧ (before d<after d ↔ Z d<0) ∧ (after d<before d ↔ 0<Z d) := by
      have vp : 0<V d := mul_pos cp (sq_pos_of_pos di.1)
      have den : 0<(1+r^2*V d)*(1+V d) := by positivity
      have fac : (before d-after d)*((1+r^2*V d)*(1+V d))=r*(1-r)*d^2*Z d := by
        dsimp only [before,after]; field_simp [(by positivity : 0<1+r^2*V d).ne',
          (by positivity : 0<1+V d).ne']; dsimp only [V,hi,lo,Z,h,c]; ring
      have gain := mul_pos (mul_pos rp (sub_pos.mpr ru)) (sq_pos_of_pos di.1)
      refine ⟨?_,?_,?_⟩
      · constructor
        · intro e
          rw [e,sub_self,zero_mul] at fac; exact (mul_eq_zero.mp fac.symm).resolve_left gain.ne'
        · intro e
          rw [e,mul_zero] at fac; exact sub_eq_zero.mp ((mul_eq_zero.mp fac).resolve_right den.ne')
      · constructor
        · intro e
          exact neg_of_mul_neg_right (fac ▸ mul_neg_of_neg_of_pos (sub_neg.mpr e) den) gain.le
        · intro e
          apply sub_neg.mp; exact neg_of_mul_neg_left (fac.symm ▸
            mul_neg_of_pos_of_neg gain e) den.le
      · constructor
        · intro e; exact pos_of_mul_pos_right (fac ▸ mul_pos (sub_pos.mpr e) den) gain.le
        · intro e; apply sub_pos.mp; exact pos_of_mul_pos_left (fac.symm ▸ mul_pos gain e) den.le
    have construct (small : p<1/2) : ∃ t∈Ioo (0:ℝ) (1/p),Z t=0 ∧ StrictMonoOn Z (Ici 0) := by
      have hpos : 0<h := by dsimp only [h]; linarith
      have mono : StrictMonoOn Z (Ici 0) := by
        intro x hx y hy xy; have hd : 0<c*(y-x)*(2+2*r+r*h*(x+y)) := by
          have a : 0≤x := hx; have b : 0≤y := hy
          exact mul_pos (mul_pos cp (sub_pos.mpr xy)) (by positivity)
        dsimp only [Z]; linarith only [hd]
      have edge : 0<Z (1/p) := by
        have eq : c*(1/p)=1-p := by dsimp only [c]; field_simp
        dsimp only [Z]; rw [eq]; dsimp only [h]; nlinarith only [mul_pos (sub_pos.mpr pu)
          (add_pos (mul_pos (by norm_num : 0<(2:ℝ)) rp) (mul_pos (mul_pos rp hpos)
            (one_div_pos.mpr pp)))]
      have low : Z 0<0 := by dsimp only [Z]; linarith only [hpos]
      have ct : Continuous Z := by dsimp only [Z]; fun_prop
      obtain ⟨t,box,hit⟩ := intermediate_value_Icc (one_div_nonneg.mpr pp.le) ct.continuousOn
        (show 0∈Icc (Z 0) (Z (1/p)) from ⟨low.le,edge.le⟩)
      exact ⟨t,⟨box.1.lt_of_ne (fun e => by rw [←e] at hit; linarith),
        box.2.lt_of_ne (fun e => by rw [e] at hit; linarith)⟩,hit,mono⟩
    constructor
    · constructor
      · rintro ⟨d,di,eq⟩; have h0 := (signs d di).1.mp eq
        have pd : p*d<1 := by have a := (lt_div_iff₀ pp).mp di.2; linarith only [a,mul_comm d p]
        have pos : 0<2+h*d := by dsimp only [h]; nlinarith only [pd,di.1]
        have k : 0<c*d*(2+2*r+r*h*d) :=
          mul_pos (mul_pos cp di.1) (by nlinarith only [mul_pos rp pos])
        dsimp only [Z,h] at h0; dsimp only [h] at k; linarith
      · intro small; obtain ⟨t,ti,eq,_⟩ := construct small; exact ⟨t,ti,(signs t ti).1.mpr eq⟩
    · intro small; obtain ⟨t,ti,hit,mono⟩ := construct small; refine ⟨t,ti,?_⟩
      intro d di; rw [(signs d di).1,(signs d di).2.1,(signs d di).2.2,←hit]
      exact ⟨mono.eq_iff_eq di.1.le ti.1.le,mono.lt_iff_lt di.1.le ti.1.le,
        mono.lt_iff_lt ti.1.le di.1.le⟩

end InformationTheory

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **Three unoriented readouts calibrate a hidden step clock but cannot label two loop currents.**
Two oriented triangular loops $0,1,2$ and $0,3,4$ share a hub. Add constant circulations $x,y$
along them, with $0<x<y$, to a known symmetric five-state array $S$. For transition arrays this is
a walk at uniform stationarity; the algebra needs no normalization. Mix the array with its square
using an unknown two-step fraction $t>0$, then average each entry with its transpose. Read
only positions $(1,3),(1,4),(0,0)$. Suppose the combined $(1,3),(1,4)$ entry of $S^2$
differs from that of $S$. Two models agree in all three readings exactly when their step
fractions agree and their currents are related by interchange, simultaneous reversal, or both.
In particular the two named loops can remain indistinguishable even with a calibrated clock.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.31, p. 181, asks about a finite stationary Markov chain.
Proved here: calibration and the full two-loop ambiguity from the three mixed-lag observations.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem unclocked_petal_flow_orientation (S : Fin 5 → Fin 5 → ℝ)
    (symm : ∀ i j, S i j = S j i) (t T x y X Y : ℝ) (tp : 0 < t)
    (xp : 0 < x) (xy : x < y) :
    let sq := fun (K : Fin 5 → Fin 5 → ℝ) i j => ∑ k,K i k*K k j
    let J := fun a b : ℝ => (![![0,a,-a,b,-b],![-a,0,a,0,0],![a,-a,0,0,0],
      ![-b,0,0,0,b],![b,0,0,-b,0]] : Fin 5 → Fin 5 → ℝ)
    let O := fun h a b i j => let K := fun m n => S m n+J a b m n
      (1-h)*(K i j+K j i)/2+h*(sq K i j+sq K j i)/2
    let read := fun h a b => (O h a b 1 3,O h a b 1 4,O h a b 0 0)
    sq S 1 3+sq S 1 4≠S 1 3+S 1 4 →
      ((read t x y=read T X Y ↔ t=T ∧ ((x=X ∧ y=Y) ∨ (x= -X ∧ y= -Y) ∨
        (x=Y ∧ y=X) ∨ (x= -Y ∧ y= -X)))) ∧
        ∃ U V : ℝ,0<U ∧ 0<V ∧ U≠x ∧ read t U V=read t x y := by
  intro sq J O read visible
  have odd a b (i j : Fin 5) : J a b j i= -J a b i j := by fin_cases i <;> fin_cases j <;> simp [J]
  have calcO h a b i j : O h a b i j=(1-h)*S i j+h*(sq S i j+sq (J a b) i j) := by
    have mix : (∑ k,(S i k+J a b i k)*(S k j+J a b k j))+
        (∑ k,(S j k+J a b j k)*(S k i+J a b k i))=2*(sq S i j+sq (J a b) i j) := by
      dsimp only [sq]; rw [←sum_add_distrib,←sum_add_distrib,mul_sum]; apply sum_congr rfl
      intro k _
      rw [symm j k,symm k i,odd a b k j,odd a b i k]; ring
    dsimp only [O,sq]; rw [mix,symm j i,odd a b i j]; ring
  have row h a b : read h a b=
      ((1-h)*S 1 3+h*(sq S 1 3-a*b),(1-h)*S 1 4+h*(sq S 1 4+a*b),
       (1-h)*S 0 0+h*(sq S 0 0-2*(a^2+b^2))) := by
    dsimp only [read]; simp only [calcO]
    congr 1 <;> simp [sq,J,Fin.sum_univ_succ] <;> ring_nf <;> simp
  refine ⟨?_,y,x,xp.trans xy,xp,xy.ne',?_⟩
  case refine_2 => rw [row,row]; simp only [mul_comm y x,add_comm (y^2) (x^2)]
  rw [row,row]; simp only [Prod.mk.injEq]; constructor
  · rintro ⟨u,v,w⟩
    have ht : t=T := by
      apply sub_eq_zero.mp; apply (mul_right_cancel₀ (sub_ne_zero.mpr visible)); rw [zero_mul]
      linear_combination u+v
    subst T
    have prod : x*y=X*Y := by apply (mul_left_cancel₀ tp.ne'); linear_combination -u
    have sqs : x^2+y^2=X^2+Y^2 := by apply (mul_left_cancel₀ tp.ne'); linear_combination -w/2
    have plus : (x+y)^2=(X+Y)^2 := by linear_combination sqs+2*prod
    have minus : (x-y)^2=(X-Y)^2 := by linear_combination sqs-2*prod
    refine ⟨rfl,?_⟩; rcases sq_eq_sq_iff_eq_or_eq_neg.mp plus with h|h <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp minus with k|k
    · exact Or.inl ⟨by linarith only [h,k],by linarith only [h,k]⟩
    · exact Or.inr (Or.inr (Or.inl ⟨by linarith only [h,k],by linarith only [h,k]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by linarith only [h,k],by linarith only [h,k]⟩))
    · exact Or.inr (Or.inl ⟨by linarith only [h,k],by linarith only [h,k]⟩)
  · rintro ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;> constructor <;>
      first | constructor <;> ring | ring

end InformationTheory

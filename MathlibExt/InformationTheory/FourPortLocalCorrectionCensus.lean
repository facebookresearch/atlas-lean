/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-!
# Three-direction local-correction error counts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.5.1, Algorithm 7.41, p. 244. Vadhan tests parities at shifted pairs of points. The simultaneous
three-direction feasibility calculation is proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.FourPortLocalCorrectionCensus

/-- **Counts contributed by a four-point orbit of two independent binary shifts.**
The four bits are the corruption indicators in order $00,01,10,11$. The five counts
are the orbit count (one), the corrupted sites, then the ordered failing starts for the
shifts $01,10,11$. A parity test fails if exactly one of its two reads is corrupted.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.5.1, Algorithm 7.41, p. 244. Vadhan tests pairs related by a fixed binary shift. The joint
four-point count vector is defined here. -/
def tally (cell : Bool × Bool × Bool × Bool) : Fin 5 → ℕ :=
  let (a,b,c,d) := cell
  let h := fun (x y : Bool) ↦ (x != y).toNat
  ![1,a.toNat+b.toNat+c.toNat+d.toNat,2*(h a b+h c d),2*(h a c+h b d),2*(h a d+h b c)]

private def representative : Fin 7 → Bool × Bool × Bool × Bool :=
  ![(false,false,false,false),(true,false,false,false),(true,true,false,false),
    (true,false,true,false),(true,false,false,true),(false,true,true,true),(true,true,true,true)]

/-- **Exact integer census of joint local-correction failures.** For any given number
of four-point orbits, total corruption weight and three directional failure counts,
the five observations are attainable exactly when seven nonnegative class counts fit
the displayed equations. They count empty, singleton, three types of parallel pairs,
triple and full orbits, respectively. Thus the conditions include whole-orbit and
divisibility constraints rather than only separate upper bounds on each error rate.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.5.1, Algorithm 7.41, p. 244. Vadhan bounds the failure probability of one parity query. The
joint integer feasibility criterion for three related directions is proved here. -/
theorem census (N w x y z : ℕ) :
    (∃ L : List (Bool × Bool × Bool × Bool),(L.map tally).sum = ![N,w,x,y,z]) ↔
      ∃ e a b c d t f : ℕ, N=e+a+b+c+d+t+f ∧ w=a+2*(b+c+d)+3*t+4*f ∧
        x=2*(a+t)+4*(c+d) ∧ y=2*(a+t)+4*(b+d) ∧ z=2*(a+t)+4*(b+c) := by
  let rep := representative
  let combine := fun e a b c d t f : ℕ ↦
    e • tally (rep 0)+a • tally (rep 1)+b • tally (rep 2)+c • tally (rep 3)+
      d • tally (rep 4)+t • tally (rep 5)+f • tally (rep 6)
  have image : ∀ L : List (Bool × Bool × Bool × Bool),
      ∃ e a b c d t f : ℕ,(L.map tally).sum=combine e a b c d t f := by
    have classes : ∀ g : Bool × Bool × Bool × Bool,∃ k : Fin 7,tally g=tally (rep k) := by decide
    intro L; induction L with
    | nil => exact ⟨0,0,0,0,0,0,0,by simp [combine]⟩
    | cons g L ih =>
      obtain ⟨e,a,b,c,d,t,f,eq⟩ := ih; obtain ⟨k,h⟩ := classes g
      simp only [List.map_cons,List.sum_cons,eq,h]; fin_cases k
      · exact ⟨e+1,a,b,c,d,t,f,by simp only [combine,add_nsmul,one_nsmul]; ac_rfl⟩
      · exact ⟨e,a+1,b,c,d,t,f,by simp only [combine,add_nsmul,one_nsmul]; ac_rfl⟩
      · exact ⟨e,a,b+1,c,d,t,f,by simp only [combine,add_nsmul,one_nsmul]; ac_rfl⟩
      · exact ⟨e,a,b,c+1,d,t,f,by simp only [combine,add_nsmul,one_nsmul]; ac_rfl⟩
      · exact ⟨e,a,b,c,d+1,t,f,by simp only [combine,add_nsmul,one_nsmul]; ac_rfl⟩
      · exact ⟨e,a,b,c,d,t+1,f,by simp only [combine,add_nsmul,one_nsmul]; ac_rfl⟩
      · exact ⟨e,a,b,c,d,t,f+1,by simp only [combine,add_nsmul,one_nsmul]; ac_rfl⟩
  have eqs e a b c d t f : combine e a b c d t f = ![N,w,x,y,z] ↔
      N=e+a+b+c+d+t+f ∧ w=a+2*(b+c+d)+3*t+4*f ∧ x=2*(a+t)+4*(c+d) ∧
        y=2*(a+t)+4*(b+d) ∧ z=2*(a+t)+4*(b+c) := by
    rw [funext_iff]; simp [combine,rep,representative,tally,Fin.forall_fin_succ]; omega
  constructor
  · rintro ⟨L,fit⟩; obtain ⟨e,a,b,c,d,t,f,eq⟩ := image L
    exact ⟨e,a,b,c,d,t,f,(eqs ..).mp (eq.symm.trans fit)⟩
  · rintro ⟨e,a,b,c,d,t,f,fit⟩; let copies (n : ℕ) (k : Fin 7) := List.replicate n (rep k)
    refine ⟨copies e 0++copies a 1++copies b 2++copies c 3++copies d 4++copies t 5++copies f 6,?_⟩
    simpa only [copies,List.map_append,List.sum_append,List.map_replicate,
      List.sum_replicate,combine]
      using (eqs e a b c d t f).mpr fit

end MathlibExt.InformationTheory.FourPortLocalCorrectionCensus

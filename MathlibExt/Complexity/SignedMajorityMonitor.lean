/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real

/-- **Four majority comparisons recover three reader gains and their noisy monitor.**
Three readers multiply a hidden sign by independent errors, themselves signs of means
$a,b,c>0$. The independent monitor has gain $0<d<1$. Read its expected product
with majority, once with no change and once for each single input complemented. No
individual input-monitor pairs are observed. All four gains are determined without
specifying the proportion of positive hidden signs.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 2.1, p. 43, defines majority on sign inputs. The calibration
of a single noisy agreement monitor by input complements is proved here. -/
theorem signed_majority_monitor (a b c d : ℝ) (pa : 0 < a) (pb : 0 < b) (pc : 0 < c)
    (md : d ∈ Set.Ioo (0 : ℝ) 1) :
    let E := fun (r : ℝ) (f : ℝ → ℝ) => ((1+r)*f 1+(1-r)*f (-1))/2
    let read := fun s t u : ℝ => E d fun m => E a fun x => E b fun y => E c fun z =>
      m*(if 0<s*x+t*y+u*z then 1 else -1)
    let h := read 1 1 1; let i := read (-1) 1 1; let j := read 1 (-1) 1; let k := read 1 1 (-1)
    let A := (h-i+j+k)/2; let B := (h+i-j+k)/2; let C := (h+i+j-k)/2; let T := (-h+i+j+k)/2
    let D := sqrt (A*B*C/T)
    0<T ∧ D<1 ∧ D=d ∧ A/D=a ∧ B/D=b ∧ C/D=c := by
  intro E read h i j k A B C T D; have pd := md.1
  have e : (A,B,C,T)=(d*a,d*b,d*c,d*a*b*c) := by
    dsimp only [A,B,C,T,h,i,j,k,read,E]; norm_num; repeat' constructor
    all_goals ring
  obtain ⟨r,s,t,u⟩ :=
    (show A=d*a ∧ B=d*b ∧ C=d*c ∧ T=d*a*b*c by simpa only [Prod.mk.injEq] using e)
  have p : 0<T := u ▸ mul_pos (mul_pos (mul_pos pd pa) pb) pc
  have dd : D=d := by
    dsimp only [D]
    rw [r,s,t,u,show d*a*(d*b)*(d*c)/(d*a*b*c)=d^2 by field_simp,sqrt_sq pd.le]
  rw [dd,r,s,t]; exact ⟨p,md.2,rfl,by field_simp,by field_simp,by field_simp⟩

end MathlibExt.Probability

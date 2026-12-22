/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory

/-- **Two distinct repeated-pair spacings force six log odds onto an arithmetic progression.**
An unlabelled bank of three paired bit experiments yields six distinct ordered log odds.
Each pair uses the same positive separation, but pair identities and the separation are
lost. Let $a,b,c,d,e$ be the five positive adjacent gaps. Equal-length pairs cannot nest:
when their lower endpoints are ordered so are their upper endpoints. The five feasible
endpoint-order patterns give the alternatives in $F$ below. Two distinct spacings work
exactly when all adjacent gaps agree. In that case the only possible spacings are one and
three times the common gap. In odds coordinates the exceptional bank is geometric.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.24, p. 179, poses a problem with repeated Bernoulli trials.
Proved here: the exceptional configuration and both distances for three unlabelled pairs.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem six_odds_pair_spacing_rigidity (a b c d e : ℝ) (pos : 0 < a ∧ 0 < b ∧ 0 < c ∧
    0 < d ∧ 0 < e) :
    let F := fun t : ℝ => (a=t ∧ c=t ∧ e=t) ∨ (a=t ∧ c+d=t ∧ d+e=t) ∨
      (a+b=t ∧ b+c=t ∧ e=t) ∨ (a+b=t ∧ b+c+d=t ∧ d+e=t) ∨
      (a+b+c=t ∧ b+c+d=t ∧ c+d+e=t)
    ((∃ t u : ℝ,t<u ∧ F t ∧ F u) ↔ a=b ∧ b=c ∧ c=d ∧ d=e) ∧
      (a=b → b=c → c=d → d=e → ∀ t : ℝ,F t ↔ t=a ∨ t=3*a) := by
  intro F; obtain ⟨ap,bp,cp,dp,ep⟩ := pos
  have arithmetic (ab : a=b) (bc : b=c) (cd : c=d) (de : d=e) (t : ℝ) :
      F t ↔ t=a ∨ t=3*a := by
    subst e; subst d; subst c; subst b; constructor
    · rintro (⟨h,_,_⟩|⟨h,j,_⟩|⟨h,_,j⟩|⟨h,j,_⟩|⟨h,_,_⟩)
      · exact Or.inl h.symm
      · exfalso; linarith only [h,j,ap]
      · exfalso; linarith only [h,j,ap]
      · exfalso; linarith only [h,j,ap]
      · right; linarith only [h]
    · rintro (rfl|rfl)
      · exact Or.inl ⟨rfl,rfl,rfl⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by ring,by ring,by ring⟩)))
  refine ⟨⟨?_,?_⟩,arithmetic⟩
  · rintro ⟨t,u,tu,x,y⟩; rcases x with x|x|x|x|x <;> rcases y with y|y|y|y|y
    all_goals obtain ⟨h,i,j⟩ := x; obtain ⟨k,l,m⟩ := y; refine ⟨?_,?_,?_,?_⟩ <;>
      linarith only [ap,bp,cp,dp,ep,tu,h,i,j,k,l,m]
  · rintro ⟨ab,bc,cd,de⟩; refine ⟨a,3*a,by linarith only [ap],?_,?_⟩
    · exact (arithmetic ab bc cd de _).mpr (Or.inl rfl)
    · exact (arithmetic ab bc cd de _).mpr (Or.inr rfl)

end InformationTheory

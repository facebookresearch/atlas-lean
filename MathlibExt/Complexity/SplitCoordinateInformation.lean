/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.MutualInformation
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Tactic.Linarith

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

open InformationTheory

private noncomputable abbrev H {Ω E : Type*} [Fintype E] (p : PMF Ω) (u : Ω → E) :=
  shannonEntropy (p.map u)
private lemma regroup {Ω E F : Type*} [Finite Ω] [Fintype E] [Fintype F]
    (p : PMF Ω) (u : Ω → E) (v : Ω → F) (same : ∀ i j, u i = u j ↔ v i = v j) : H p u = H p v := by
  classical
  let := Fintype.ofFinite Ω
  have mass (i) : (p.map u) (u i) = (p.map v) (v i) := by
    simp only [PMF.map_apply,tsum_fintype]; apply sum_congr rfl; intro j _; rw [same i j]
  have h := sum_mul_log_map p u; simp_rw [mass] at h; rw [sum_mul_log_map p v] at h
  have pos := Real.log_pos one_lt_two
  dsimp only [H]; exact mul_right_cancel₀ pos.ne' (neg_inj.mp h.symm)
private lemma independent_entropy {A B X Y : Type*} [Fintype X] [Fintype Y]
    (p : PMF A) (q : PMF B) (f : A → X) (g : B → Y) :
    H (prodJoint p q) (Prod.map f g) = H p f + H q g := by
  let u := p.map f; let v := q.map g
  have map : (prodJoint p q).map (Prod.map f g) = prodJoint u v := by
    simp [prodJoint,u,v,PMF.map_bind,PMF.bind_map,PMF.map_comp,Function.comp_def,Prod.map]
  have fst : (prodJoint u v).map Prod.fst = u := by
    simp only [prodJoint,PMF.map_bind,PMF.map_comp,Function.comp_def]
    change (u.bind fun x => v.map (Function.const Y x)) = u
    simp [PMF.map_const]
  have snd : (prodJoint u v).map Prod.snd = v := by
    simp only [prodJoint,PMF.map_bind,PMF.map_comp,Function.comp_def,PMF.bind_const]
    exact PMF.map_id v
  have mi := mutualInfo_prodJoint u v; rw [mutualInfo_eq_finiteMutualInformation,
    finiteMutualInformation_eq,fst,snd,mul_eq_zero] at mi
  have zero := mi.resolve_right (Real.log_pos one_lt_two).ne'
  dsimp only [H]; rw [map]; dsimp only [H,u,v] at *; linarith

private lemma splitH {Ω A B X Y : Type*} [Fintype X] [Fintype Y] (p : PMF Ω)
    (l : Ω → A) (r : Ω → B) (ind : p.map (fun x => (l x, r x)) = prodJoint (p.map l) (p.map r))
    (f : A → X) (g : B → Y) : H p (fun x => (f (l x),g (r x))) =
      H p (fun x => f (l x)) + H p (fun x => g (r x)) := by
  have hh := independent_entropy (p.map l) (p.map r) f g
  rw [← ind] at hh; simpa only [H,PMF.map_comp,Function.comp_def,Prod.map_apply] using hh

/-- **Information in two independent input pairs.** Let $(A,B)$ and $(C,D)$ be independent
finite-valued pairs on a finite probability space, with arbitrary dependence within each
pair. Let $M$ be any finite-valued transcript jointly distributed with them. The sum of the
information about $A$ in $M$ given $(B,D)$ and the information about $C$ in $M$ given $(A,D)$
is at most the information about $(A,C)$ in $M$ given $(B,D)$. All information quantities
are conditional mutual informations in bits. The prefix side information need not include $B$
when accounting for the second coordinate.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Chapter 6, Lemma 6.15, pp. 86–87.
This is one directional bound for two coordinate pairs, not the full arbitrary-length sum. -/
theorem split_coordinate_information {Ω A B C D M : Type*} [Finite Ω] [Fintype A] [Fintype B]
    [Fintype C] [Fintype D] [Fintype M] (p : PMF Ω) (a : Ω → A) (b : Ω → B)
    (c : Ω → C) (d : Ω → D) (m : Ω → M)
    (ind : p.map (fun x => ((a x, b x), (c x, d x))) =
      prodJoint (p.map (fun x => (a x, b x))) (p.map (fun x => (c x, d x)))) :
    finiteConditionalMutualInformation (p.map fun x => (a x, m x, b x, d x)) +
      finiteConditionalMutualInformation (p.map fun x => (c x, m x, a x, d x)) ≤
      finiteConditionalMutualInformation (p.map fun x => ((a x, c x),m x, b x, d x)) := by
  have reg1 : H p (fun x => (m x,(b x, d x))) =
      H p (fun x => (b x, d x, m x)) := by
    apply regroup; intro i j; simp only [Prod.mk.injEq]; tauto
  have reg2 : H p (fun x => (a x, m x,(b x, d x))) =
      H p (fun x => (a x, b x, d x, m x)) := by
    apply regroup; intro i j; simp only [Prod.mk.injEq]; tauto
  have reg3 : H p (fun x => (c x,(a x, d x))) =
      H p (fun x => (a x, c x, d x)) := by
    apply regroup; intro i j; simp only [Prod.mk.injEq]; tauto
  have reg4 : H p (fun x => (m x,(a x, d x))) =
      H p (fun x => (a x, d x, m x)) := by
    apply regroup; intro i j; simp only [Prod.mk.injEq]; tauto
  have reg5 : H p (fun x => (c x, m x,(a x, d x))) =
      H p (fun x => (a x, c x, d x, m x)) := by
    apply regroup; intro i j; simp only [Prod.mk.injEq]; tauto
  have reg6 : H p (fun x => ((a x, c x), (b x, d x))) =
      H p (fun x => (a x, b x, c x, d x)) := by
    apply regroup; intro i j; simp only [Prod.mk.injEq]; tauto
  have reg7 : H p (fun x => ((a x, c x),m x,(b x, d x))) =
      H p (fun x => (a x, b x, c x, d x, m x)) := by
    apply regroup; intro i j; simp only [Prod.mk.injEq]; tauto
  have reg8 : H p (fun x => (c x,(a x, d x, m x))) =
      H p (fun x => (a x, c x, d x, m x)) := by
    apply regroup; intro i j; simp only [Prod.mk.injEq]; tauto
  have reg9 : H p (fun x => (b x,(a x, d x, m x))) =
      H p (fun x => (a x, b x, d x, m x)) := by
    apply regroup; intro i j; simp only [Prod.mk.injEq]; tauto
  have reg10 : H p (fun x => (c x, b x,(a x, d x, m x))) =
      H p (fun x => (a x, b x, c x, d x, m x)) := by
    apply regroup; intro i j; simp only [Prod.mk.injEq]; tauto
  have ind0 : H p (fun x => (a x, b x, c x, d x)) =
      H p (fun x => (a x, b x)) + H p (fun x => (c x, d x)) := by
    have reg : H p (fun x => (a x, b x, c x, d x)) =
        H p (fun x => ((a x, b x), (c x, d x))) := by
      apply regroup; intro i j; simp only [Prod.mk.injEq]; tauto
    rw [reg]
    exact splitH p (fun x => (a x, b x)) (fun x => (c x, d x)) ind id id
  have ind1 : H p (fun x => (a x, b x, d x)) =
      H p (fun x => (a x, b x)) + H p (fun x => d x) := by
    have reg : H p (fun x => (a x, b x, d x)) =
        H p (fun x => ((a x, b x),d x)) := by
      apply regroup; intro i j; simp only [Prod.mk.injEq]; tauto
    rw [reg]
    exact splitH p (fun x => (a x, b x)) (fun x => (c x, d x)) ind id Prod.snd
  have ind2 : H p (fun x => (a x, c x, d x)) =
      H p (fun x => a x) + H p (fun x => (c x, d x)) := by
    exact splitH p (fun x => (a x, b x)) (fun x => (c x, d x)) ind Prod.fst id
  have ind3 : H p (fun x => (a x, d x)) =
      H p (fun x => a x) + H p (fun x => d x) := by
    exact splitH p (fun x => (a x, b x)) (fun x => (c x, d x)) ind Prod.fst Prod.snd
  have slack := finiteConditionalMutualInformation_nonneg (p.map fun x => (c x, b x, a x, d x, m x))
  simp only [finiteConditionalMutualInformation_eq,PMF.map_comp,Function.comp_def] at slack ⊢
  change 0 ≤ H p (fun x => (c x,(a x, d x, m x))) + H p (fun x => (b x,(a x, d x, m x))) -
    H p (fun x => (c x, b x,(a x, d x, m x))) - H p (fun x => (a x, d x, m x)) at slack
  change (H p (fun x => (a x,(b x, d x))) + H p (fun x => (m x,(b x, d x))) -
      H p (fun x => (a x, m x,(b x, d x))) - H p (fun x => (b x, d x))) +
    (H p (fun x => (c x,(a x, d x))) + H p (fun x => (m x,(a x, d x))) -
      H p (fun x => (c x, m x,(a x, d x))) - H p (fun x => (a x, d x))) ≤
    H p (fun x => ((a x, c x), (b x, d x))) + H p (fun x => (m x,(b x, d x))) -
      H p (fun x => ((a x, c x),m x,(b x, d x))) - H p (fun x => (b x, d x))
  simp only [reg1,reg2,reg3,reg4,reg5,reg6,reg7,reg8,reg9,reg10,ind0,ind1,ind2,ind3] at slack ⊢
  linarith

end MathlibExt.Computability.CommunicationComplexity

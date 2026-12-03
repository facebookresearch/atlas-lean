/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Ramanujan.ReciprocalPi1103.CuspKTransfer

/-! # Polynomial closure under the Russell tangent derivation -/

@[expose] public section

namespace Ramanujan1103.Selector
open Guillera1103.Russell29
noncomputable section

private abbrev MN := ℤ × ℕ × ℕ
private def timesMon (a b : MN) : MN := (a.1*b.1,a.2.1+b.2.1,a.2.2+b.2.2)

private lemma eval_times (m : MN) (l : List MN) (p q : ℝ) :
    evalM (l.map (timesMon m)) p q = ((m.1:ℝ)*p^m.2.1*q^m.2.2)*evalM l p q := by
  induction l with
  | nil => simp [evalM]
  | cons a l ih => simp only [List.map_cons,evalM_cons,ih,timesMon,Int.cast_mul,pow_add]; ring

private lemma eval_append (a b : List MN) (p q : ℝ) : evalM (a++b) p q = evalM a p q + evalM b p q := by
  simp [evalM]

private lemma eval_prod_list (a b : List MN) (p q : ℝ) :
    evalM (a.flatMap (fun m => b.map (timesMon m))) p q = evalM a p q * evalM b p q := by
  induction a with
  | nil => simp [evalM]
  | cons a l ih => simp only [List.flatMap_cons,eval_append,eval_times,ih,evalM_cons]; ring

private lemma eval_neg_list (a : List MN) (p q : ℝ) :
    evalM (a.map (fun m => (-m.1,m.2))) p q = -evalM a p q := by
  induction a with
  | nil => simp [evalM]
  | cons m l ih => simp only [List.map_cons,evalM_cons,ih,Int.cast_neg]; ring

theorem isListPoly_tangent {f : BiFun} (hf : IsListPoly f) : IsListPoly (tangentOp f) := by
  obtain ⟨l,rfl⟩ := hf
  let prod := fun a b : List MN => a.flatMap (fun m => b.map (timesMon m))
  refine ⟨prod (dV monos) (dU l) ++ (prod (dU monos) (dV l)).map (fun m => (-m.1,m.2)),?_⟩
  funext p q
  have fst (m : List MN) : deriv (fun a : ℝ => evalM m a q) p = evalM (dU m) p q := by
    have h := hasDerivAt_evalM m (hasDerivAt_const p q)
    simpa only [mul_zero,add_zero] using h.deriv
  unfold tangentOp P
  rw [(hasDerivAt_evalM_snd monos _ _).deriv,(hasDerivAt_evalM_snd l _ _).deriv,fst,fst,
    eval_append,eval_neg_list,eval_prod_list,eval_prod_list, sub_eq_add_neg]

theorem isListPoly_sumCoord : IsListPoly sumCoord := by
  refine ⟨[(1,0,0),(1,2,0),(-1,0,2)],?_⟩; funext p q
  simp [evalM,sumCoord,sub_eq_add_neg,add_assoc]

theorem isListPoly_prodCoord : IsListPoly prodCoord := by
  refine ⟨[(1,2,0)],?_⟩; funext p q; simp [evalM,prodCoord]

end
end Ramanujan1103.Selector

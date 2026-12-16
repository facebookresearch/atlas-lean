/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphEmitterHost
public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphColorCorrect

/-! # Direct SAT machine composition

The first machine computes the existing SAT-to-coloring map on every SAT word. Its image
contains only valid graphs, so the second machine uses the proved valid-word host run. Both
machines actually halt with their work stacks cleared; the copy loops and their lengths are
charged using the existing finite TM2 composition implementation.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget.EmitMwer

open Turing Function MetaMathlibExt MetaMathlibExt.TM2Program
open Cslib.Complexity.Karp

private def colorStacks : List EmitColor.K := [.T, .O, .N, .R, .D, .E, .A, .P, .F, .U, .X, .B, .W]

private def colorComp : Cslib.Complexity.Host.Comp :=
  TokThen.comp emitColor colorStacks (by decide) (fun k => by cases k <;> decide)

private noncomputable def colorPoly : Polynomial ℕ :=
  Polynomial.C 500 * (Polynomial.X + 1) ^ 4 + Polynomial.C 2 * Polynomial.X + Polynomial.C 3

-- This is the existing tokenize-then-emit computation with its real generic host cleanup.
private noncomputable def colorRaw :
    TM2ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) reduceCol :=
  Cslib.Complexity.Host.reduction (c := colorComp) (cX := .inl .X) (cO := .inr EmitColor.K.O)
    (gX := Cslib.Complexity.SatVerifier.Sym.bit) (start := TokThen.start emitColor)
    (done := TokThen.fin emitColor) (Equiv.refl Bool) reduceCol colorPoly rfl fun x => by
      obtain ⟨v, S', r, h⟩ := TokThen.run emitColor x
      refine ⟨v, S', r.mono ?_, ?_⟩
      · simp [colorPoly]
        omega
      · rw [out_emitColor] at h
        change S' (Sum.inr EmitColor.K.O) = List.map id (reduceCol x)
        rw [List.map_id]
        simpa [emitColor] using h

private noncomputable def mwerHost : FinTM2 :=
  Cslib.Complexity.Host.rtm emitterComp K.X K.O Cslib.Complexity.SatVerifier.Sym.bit
    Lab.readN Lab.done

private noncomputable def hostPoly : Polynomial ℕ :=
  Cslib.Complexity.Host.rtime emitterComp K.X K.O Cslib.Complexity.SatVerifier.Sym.bit
    Lab.readN Lab.done validPoly

-- The second machine is proved only on the actual image of the first, with all SAT words kept.
private noncomputable def mwerImageOutputs (x : List Bool) :
    TM2OutputsInTime mwerHost (reduceCol x) (some (reduceSatMwer x))
      (hostPoly.eval (reduceCol x).length) := by
  have hrun : RunLe mwerHost.m (hostPoly.eval (reduceCol x).length)
      (initList mwerHost (reduceCol x)) (haltList mwerHost (reduceSatMwer x)) := by
    obtain ⟨n, es, hx, hes⟩ := reduceCol_valid_graph x
    have hr := valid_host_run n es hes
    have hred : reduceSatMwer x = BitstringEncoding.bitEncode (instanceOfGraph n es) := by
      have hvalid : es.all (fun e => decide (e.1 < n ∧ e.2 < n)) = true :=
        List.all_eq_true.mpr (fun e he => by simpa using hes e he)
      simp only [reduceSatMwer, hx, reduceMwer, decodeE_encodeE, hvalid, ite_true]
    rw [← hx, ← hred] at hr
    simpa [mwerHost, hostPoly, Cslib.Complexity.Host.rtm, Cslib.Complexity.Host.initList_eq,
      Cslib.Complexity.Host.haltList_eq] using hr
  refine ⟨⟨Classical.choose hrun, ?_⟩, (Classical.choose_spec hrun).1⟩
  change (flip bind mwerHost.step)^[Classical.choose hrun]
    (some (initList mwerHost (reduceCol x))) = some (haltList mwerHost (reduceSatMwer x))
  exact (Classical.choose_spec hrun).2

private noncomputable def satPoly : Polynomial ℕ :=
  colorRaw.time + Polynomial.C 4 * TM2Composition.midPoly colorRaw + Polynomial.C 2 +
    hostPoly.comp (TM2Composition.midPoly colorRaw)

-- The actual four composition phases run for every SAT word, with no global graph-map premise.
private noncomputable def satOutputs (x : List Bool) :
    TM2OutputsInTime (TM2Composition.compTM colorRaw.tm mwerHost colorRaw.outputAlphabet)
      (List.map colorRaw.inputAlphabet.invFun x) (some (reduceSatMwer x))
      (satPoly.eval x.length) := by
  let φ := colorRaw.outputAlphabet.toFun
  let inp := List.map colorRaw.inputAlphabet.invFun x
  let L := List.map colorRaw.outputAlphabet.invFun (reduceCol x)
  let inp₂ := reduceCol x
  let out := reduceSatMwer x
  obtain ⟨⟨s₁, e₁⟩, hs₁⟩ := colorRaw.outputsFun x
  obtain ⟨⟨s₂, e₂⟩, hs₂⟩ := mwerImageOutputs x
  change (flip bind colorRaw.tm.step)^[s₁] (some (initList colorRaw.tm inp)) =
    some (haltList colorRaw.tm L) at e₁
  change (flip bind mwerHost.step)^[s₂] (some (initList mwerHost inp₂)) =
    some (haltList mwerHost out) at e₂
  have P₁ : (flip bind (TM2.step (TM2Composition.prog colorRaw.tm mwerHost φ)))^[s₁]
      (some (TM2Composition.emb₁ (M₂ := mwerHost) (initList colorRaw.tm inp))) =
      some (TM2Composition.emb₁ (M₂ := mwerHost) (haltList colorRaw.tm L)) :=
    TM2Composition.iter_sim (TM2Composition.emb₁ (M₂ := mwerHost))
      (fun _ _ h => TM2Composition.step_emb₁ (M₁ := colorRaw.tm) (M₂ := mwerHost) φ h) _ _ _ e₁
  have P₂ : (flip bind (TM2.step (TM2Composition.prog colorRaw.tm mwerHost φ)))^[2 * L.length + 1]
      (some (TM2Composition.emb₁ (M₂ := mwerHost) (haltList colorRaw.tm L))) =
      some ⟨some (TM2Composition.pop2 colorRaw.tm mwerHost),
        (colorRaw.tm.initialState, mwerHost.initialState, none),
        TM2Composition.mkStk colorRaw.tm mwerHost
          (update (haltList colorRaw.tm L).stk colorRaw.tm.k₁ []) (fun _ => [])
          ((L.map φ).reverse ++ [])⟩ :=
    TM2Composition.copy₁ (M₁ := colorRaw.tm) (M₂ := mwerHost) φ L
      colorRaw.tm.initialState mwerHost.initialState none (haltList colorRaw.tm L).stk
      (fun _ => []) [] (TM2Composition.haltList_stk_self _ _)
  have hT : ((L.map φ).reverse ++ []).reverse ++ [] = inp₂ := by
    simp [L, inp₂, φ, List.map_map, Function.comp_def]
  have P₃ : (flip bind (TM2.step (TM2Composition.prog colorRaw.tm mwerHost φ)))
      ^[2 * ((L.map φ).reverse ++ []).length + 1]
      (some ⟨some (TM2Composition.pop2 colorRaw.tm mwerHost),
        (colorRaw.tm.initialState, mwerHost.initialState, none),
        TM2Composition.mkStk colorRaw.tm mwerHost
          (update (haltList colorRaw.tm L).stk colorRaw.tm.k₁ []) (fun _ => [])
          ((L.map φ).reverse ++ [])⟩) =
      some (TM2Composition.emb₂ (M₁ := colorRaw.tm) (initList mwerHost inp₂)) := by
    erw [TM2Composition.copy₂ (M₁ := colorRaw.tm) (M₂ := mwerHost) φ,
      TM2Composition.update_haltList_stk]
    erw [hT, TM2Composition.update_nil_eq_initList]
    rfl
  have P₄ : (flip bind (TM2.step (TM2Composition.prog colorRaw.tm mwerHost φ)))^[s₂]
      (some (TM2Composition.emb₂ (M₁ := colorRaw.tm) (initList mwerHost inp₂))) =
      some (TM2Composition.emb₂ (M₁ := colorRaw.tm) (haltList mwerHost out)) :=
    TM2Composition.iter_sim (TM2Composition.emb₂ (M₁ := colorRaw.tm))
      (fun _ _ h => TM2Composition.step_emb₂ (M₁ := colorRaw.tm) (M₂ := mwerHost) φ h) _ _ _ e₂
  refine ⟨⟨s₂ + (2 * ((L.map φ).reverse ++ []).length + 1) + (2 * L.length + 1) + s₁, ?_⟩, ?_⟩
  · change (flip bind (TM2Composition.compTM colorRaw.tm mwerHost φ).step)^[_]
        (some (initList (TM2Composition.compTM colorRaw.tm mwerHost φ) inp)) =
      Option.map (haltList (TM2Composition.compTM colorRaw.tm mwerHost φ)) (some out)
    rw [TM2Composition.initList_compTM (M₁ := colorRaw.tm) (M₂ := mwerHost) φ]
    simp only [Option.map]
    erw [TM2Composition.haltList_compTM (M₁ := colorRaw.tm) (M₂ := mwerHost) φ]
    change (flip bind (TM2.step (TM2Composition.prog colorRaw.tm mwerHost φ)))^[_] _ = _
    erw [iterate_add_apply, iterate_add_apply, iterate_add_apply]
    erw [P₁, P₂, P₃, P₄]
    rfl
  · change s₁ ≤ colorRaw.time.eval x.length at hs₁
    change s₂ ≤ hostPoly.eval (reduceCol x).length at hs₂
    have hlen := TM2Composition.length_iter colorRaw.tm colorRaw.tm.k₁ _ _ _ e₁
    rw [TM2Composition.haltList_stk_self] at hlen
    have hinit := TM2Composition.initList_stk_length_le colorRaw.tm inp colorRaw.tm.k₁
    have hL : L.length = (reduceCol x).length := by simp [L]
    have hinp : inp.length = x.length := by simp [inp]
    have hm : (reduceCol x).length ≤
        x.length + TM2Composition.pushBound colorRaw.tm * colorRaw.time.eval x.length := by
      have := Nat.mul_le_mul_left (TM2Composition.pushBound colorRaw.tm) hs₁
      omega
    have hp₂ := TM2Composition.eval_mono hostPoly hm
    have hmid : (TM2Composition.midPoly colorRaw).eval x.length =
        x.length + TM2Composition.pushBound colorRaw.tm * colorRaw.time.eval x.length := by
      simp only [TM2Composition.midPoly, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_C]
    simp only [satPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_comp, hmid]
    simp only [List.length_append, List.length_reverse, List.length_map, List.length_nil,
      Nat.add_zero, hL]
    omega

/-- A genuine globally bounded SAT-to-MWER computation on raw bit lists. -/
private noncomputable def satRaw :
    TM2ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) reduceSatMwer where
  tm := TM2Composition.compTM colorRaw.tm mwerHost colorRaw.outputAlphabet
  inputAlphabet := colorRaw.inputAlphabet
  outputAlphabet := Equiv.refl Bool
  time := satPoly
  outputsFun x := by
    change TM2OutputsInTime (TM2Composition.compTM colorRaw.tm mwerHost colorRaw.outputAlphabet)
      (List.map colorRaw.inputAlphabet.invFun x) (some (List.map id (reduceSatMwer x)))
      (satPoly.eval x.length)
    erw [List.map_id (reduceSatMwer x)]
    exact satOutputs x

-- Canonical input decoding and output encoding preserve the full SAT-word quantification.
theorem isPolyTime_reduceSatMwer : ComplexityTheory.IsPolyTime reduceSatMwer := by
  obtain ⟨h⟩ := tm2ComputableInPolyTime_comp Cslib.Complexity.DenseSAT.DecodeBits.computable satRaw
  exact tm2ComputableInPolyTime_comp (f := reduceSatMwer) (g := id) h
    Cslib.Complexity.DenseSAT.EncodeBits.computable

end Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget.EmitMwer

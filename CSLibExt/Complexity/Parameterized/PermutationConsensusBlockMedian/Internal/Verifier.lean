/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.Parameterized.PermutationConsensusBlockMedian.Internal.MoveBudget
public import CSLibExt.Complexity.Parameterized.PermutationConsensusBlockMedian.Internal.VerifierSpec
public import CSLibExt.Computability.Complexity.Host
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PairSplit
public import Mathlib.Tactic.FinCases
public import MathlibExt.Computability.BinaryNatEncoding

/-!
# Compose the verifier

Embed the four components in a common program, alias producer and consumer stacks at their
interfaces, and use the standard host to obtain a polynomial-time Boolean relation.
-/

@[expose] public section

section

open Turing Function Computability MetaMathlibExt MetaMathlibExt.TM2Program
open MetaMathlibExt.TM2Embedding MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding

namespace Cslib.Complexity.PermutationConsensus.BlockMedianInternal.Machine.MainMachine

open MachineSpec

inductive K
  | inst (k : InstanceNormalize.K)
  | cert (k : CertificatePrepare.K)
  | seq (k : PathSequence.K)
  | budget (k : MoveBudget.K)
  deriving DecidableEq

instance : Fintype K where
  elems := Finset.univ.image K.inst ∪ Finset.univ.image K.cert ∪ Finset.univ.image K.seq ∪
    Finset.univ.image K.budget
  complete k := by cases k <;> simp

@[reducible] def Γ : K → Type
  | .inst _ | .seq _ => Bool
  | .cert k => CertificatePrepare.Γ k
  | .budget k => MoveBudget.Γ k

inductive Lab
  | inst (l : InstanceNormalize.Lab)
  | cert (l : CertificatePrepare.Lab)
  | seq (l : PathSequence.Label)
  | budget (l : MoveBudget.Lab)
  | yes | no
  deriving DecidableEq

instance : Fintype Lab where
  elems := {Lab.yes, .no} ∪ Finset.univ.image Lab.inst ∪ Finset.univ.image Lab.cert ∪
    Finset.univ.image Lab.seq ∪ Finset.univ.image Lab.budget
  complete l := by cases l <;> simp

abbrev cx : K := .inst (.outer .input)
abbrev cw : K := .cert (.bits (.outer .input))
abbrev instStart : InstanceNormalize.Lab := .outer .read
abbrev certStart : CertificatePrepare.Lab := .outer (FixedFrames.entry 5 0)

def instEmb : SEmb (fun _ : InstanceNormalize.K => Bool) Γ where
  e := .inst
  inj _ _ h := K.inst.inj h
  ι _ := Equiv.refl Bool

def certEmb : SEmb CertificatePrepare.Γ Γ where
  e := .cert
  inj _ _ h := K.cert.inj h
  ι _ := Equiv.refl _

def traceSlot : PathSequence.Job → Fin 5
  | .center => 1
  | .target i => i.succ.succ

-- Alias the producers' output ports rather than copying the three rows and four traces.
def seqPort : PathSequence.K → K
  | .trace job => .cert (.bits (.outer (.slot (traceSlot job))))
  | .target i => .inst (.row i .output)
  | .cell (.move .row) => .cert (.bits (.norm .output))
  | k => .seq k

def seqBack : K → Option PathSequence.K
  | .cert (.bits (.outer (.slot i))) =>
    if i.val = 1 then some (.trace .center)
    else if h : i.val - 2 < 3 then some (.trace (.target ⟨i.val-2, h⟩)) else none
  | .inst (.row i .output) => some (.target i)
  | .cert (.bits (.norm .output)) => some PathSequence.current
  | .seq k => some k
  | _ => none

lemma seqBack_port (k : PathSequence.K) : seqBack (seqPort k) = some k := by
  cases k with
  | trace j => cases j with
    | center => rfl
    | target i => fin_cases i <;> rfl
  | cell k => cases k with
    | move k => cases k <;> rfl
    | _ => rfl
  | _ => rfl

def seqEmb : SEmb (fun _ : PathSequence.K => Bool) Γ where
  e := seqPort
  inj a b h := Option.some.inj ((seqBack_port a).symm.trans ((congrArg seqBack h).trans
    (seqBack_port b)))
  ι k := by
    cases k with
    | cell k => cases k with
      | move k => cases k <;> exact Equiv.refl _
      | _ => exact Equiv.refl _
    | _ => exact Equiv.refl _

def costPort : MoveBudget.K → K
  | .count => .seq PathSequence.K.count
  | .threshold => .inst .thresholdOut
  | k => .budget k

def costEmb : SEmb MoveBudget.Γ Γ where
  e := costPort
  inj a b h := by cases a <;> cases b <;> cases h <;> rfl
  ι k := by cases k <;> exact Equiv.refl _

def instLabel : InstanceNormalize.Lab → Lab
  | .yes => .cert certStart
  | .no => .no
  | l => .inst l

def certLabel : CertificatePrepare.Lab → Lab
  | .yes => .seq PathSequence.start
  | .no => .no
  | l => .cert l

def seqLabel : PathSequence.Label → Lab
  | .yes => .budget .tally
  | .no => .no
  | l => .seq l

def costLabel : MoveBudget.Lab → Lab
  | .yes => .yes
  | .no => .no
  | l => .budget l

def prog : Lab → TM2.Stmt Γ Lab Bool
  | .inst l => mapS instEmb instLabel (InstanceNormalize.prog l)
  | .cert l => mapS certEmb certLabel (CertificatePrepare.prog l)
  | .seq l => mapS seqEmb seqLabel (PathSequence.prog l)
  | .budget l => mapS costEmb costLabel (MoveBudget.prog l)
  | .yes | .no => .halt

private lemma instOK : Embeds instEmb instLabel InstanceNormalize.prog prog := by
  intro l
  cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

private lemma certOK : Embeds certEmb certLabel CertificatePrepare.prog prog := by
  intro l
  cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

private lemma seqOK : Embeds seqEmb seqLabel PathSequence.prog prog := by
  intro l
  cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

private lemma costOK : Embeds costEmb costLabel MoveBudget.prog prog := by
  intro l
  cases l <;> exact Or.inl rfl

def layout (I : InstanceNormalize.K → Bits)
    (W : (k : CertificatePrepare.K) → List (CertificatePrepare.Γ k)) : (k : K) → List (Γ k)
  | .inst k => I k
  | .cert k => W k
  | .seq _ | .budget _ => []

abbrev init (x w : Bits) := layout (InstanceNormalize.init x) (CertificatePrepare.init w)

private lemma post_inst {x w : Bits} {T : InstanceNormalize.K → Bits} {U : (k : K) → List (Γ k)}
    (hI : Agree instEmb T U) (hF : Frame instEmb (init x w) U) :
    U = layout T (CertificatePrepare.init w) := by
  funext k
  cases k with
  | inst k => exact (hI k).trans (List.map_id _)
  | _ => exact hF _ (fun j hj => by cases hj)

private lemma post_cert {I : InstanceNormalize.K → Bits} {w : Bits}
    {T : (k : CertificatePrepare.K) → List (CertificatePrepare.Γ k)} {U : (k : K) → List (Γ k)}
    (hW : Agree certEmb T U) (hF : Frame certEmb (layout I (CertificatePrepare.init w)) U) :
    U = layout I T := by
  funext k
  cases k with
  | cert k => exact (hW k).trans (List.map_id _)
  | _ => exact hF _ (fun j hj => by cases hj)

private lemma seq_input (a b c : List ℕ) (t : ℕ) (seed : List ℕ)
    (paths : CertificatePrepare.PathBits) :
    Agree seqEmb (PathSequence.init (bitEncode seed) (traces paths) (targets a b c))
      (layout (InstanceNormalize.output a b c t) (CertificatePrepare.output seed paths)) := by
  intro k
  cases k with
  | trace job =>
    cases job with
    | center => exact (List.map_id _).symm
    | target i => fin_cases i <;> exact (List.map_id _).symm
  | target i => exact (List.map_id _).symm
  | cell k =>
    cases k with
    | move k => cases k <;> first | rfl | exact (List.map_id _).symm
    | _ => rfl
  | _ => rfl

private lemma phase_inst (x w : Bits) (v : Bool) :
    ∃ v' T, RunLe prog (17 * x.length + 14) ⟨some (.inst instStart), v, init x w⟩
      ⟨some (if (InstanceNormalize.decode x).isSome then .cert certStart else .no), v', T⟩ ∧
      ∀ a b c t, InstanceNormalize.decode x = some (a, b, c, t) →
        T = layout (InstanceNormalize.output a b c t) (CertificatePrepare.init w) := by
  obtain ⟨v', S, hr, hout⟩ := InstanceNormalize.run x v
  have hA : Agree instEmb (InstanceNormalize.init x) (init x w) :=
    fun _ => (List.map_id _).symm
  obtain ⟨T, ht, ha, hf⟩ := runLe_embed instLabel instOK hr hA
  refine ⟨v', T, ?_, ?_⟩
  · cases he : InstanceNormalize.decode x <;> simpa [he, instLabel] using ht
  · intro a b c t he
    rw [post_inst ha hf, hout a b c t he]

private lemma phase_cert (I : InstanceNormalize.K → Bits) (w : Bits) (v : Bool) :
    ∃ v' T, RunLe prog (CertificatePrepare.budget w.length)
      ⟨some (.cert certStart), v, layout I (CertificatePrepare.init w)⟩
      ⟨some (if (CertificatePrepare.decode w).isSome then .seq PathSequence.start else .no), v',
        T⟩ ∧
      ∀ seed paths, CertificatePrepare.decode w = some (seed, paths) →
        T = layout I (CertificatePrepare.output seed paths) := by
  obtain ⟨v', S, hr, hout⟩ := CertificatePrepare.run w v
  have hA : Agree certEmb (CertificatePrepare.init w) (layout I (CertificatePrepare.init w)) :=
    fun _ => (List.map_id _).symm
  obtain ⟨T, ht, ha, hf⟩ := runLe_embed certLabel certOK hr hA
  have he : certLabel certStart = .cert certStart := rfl
  rw [he] at ht
  refine ⟨v', T, ?_, ?_⟩
  · cases he : CertificatePrepare.decode w <;> simpa [he, certLabel] using ht
  · intro seed paths he
    rw [post_cert ha hf, hout seed paths he]

private lemma phase_seq (a b c seed : List ℕ) (t : ℕ) (p : CertificatePrepare.PathBits) (v : Bool) :
    let P := PathSequence.verify (bitEncode seed) (traces p) (targets a b c)
    let C := PathSequence.budget (PathSequence.inputSize (bitEncode seed) (traces p) (targets a b
      c))
    ∃ v' T, RunLe prog C ⟨some (.seq PathSequence.start), v,
      layout (InstanceNormalize.output a b c t) (CertificatePrepare.output seed p)⟩
      ⟨some (if P.isSome then .budget .tally else .no), v', T⟩ ∧
      ∀ k, P = some k → Agree costEmb (MoveBudget.init (List.replicate k true) t) T := by
  dsimp only
  obtain ⟨v', S, hr, hout⟩ := PathSequence.run (bitEncode seed) (traces p) (targets a b c) v
  obtain ⟨T, ht, ha, hf⟩ := runLe_embed seqLabel seqOK hr (seq_input a b c t seed p)
  have hh : seqLabel PathSequence.start = .seq PathSequence.start := rfl
  rw [hh] at ht
  refine ⟨v', T, ?_, ?_⟩
  · cases he : PathSequence.verify (bitEncode seed) (traces p) (targets a b c) <;>
      simpa [he, seqLabel] using ht
  · intro k hk q
    cases q with
    | count =>
      have he := ha PathSequence.K.count
      change T (.seq PathSequence.K.count) = (S PathSequence.K.count).map id at he
      change T (.seq PathSequence.K.count) = (List.replicate k true).map id
      rw [hout k hk] at he
      exact he
    | threshold =>
      have he : T (.inst .thresholdOut) = encodeNat t := by
        refine (hf (.inst .thresholdOut) ?_).trans rfl
        intro q
        cases q with
        | trace j => cases j <;> intro h <;> cases h
        | cell j => cases j with
          | move j => cases j <;> intro h <;> cases h
          | _ => intro h; cases h
        | _ => intro h; cases h
      exact he.trans (List.map_id _).symm
    | emit j =>
      have he : T (.budget (.emit j)) = [] := by
        apply hf
        intro q
        cases q with
        | trace x => cases x <;> intro h <;> cases h
        | cell x => cases x with
          | move x => cases x <;> intro h <;> cases h
          | _ => intro h; cases h
        | _ => intro h; cases h
      cases j <;> exact he

lemma run (x w : Bits) (v : Bool) :
    ∃ v' T, RunLe prog (machineBudget (x.length + w.length))
      ⟨some (.inst instStart), v, init x w⟩
      ⟨some (if check x w then .yes else .no), v', T⟩ := by
  let n := x.length+w.length
  have hx : x.length ≤ n := Nat.le_add_right _ _
  have hw : w.length ≤ n := Nat.le_add_left _ _
  have hb₁ : 17*x.length+14 ≤ 17*n+14 := by omega
  have hb₂ := cert_budget_mono hw
  obtain ⟨v₁, T₁, r₁, o₁⟩ := phase_inst x w v
  cases hi : InstanceNormalize.decode x with
  | none =>
    have hcheck : check x w = false := by simp [check, hi]
    refine ⟨v₁, T₁, ?_⟩
    have hb : 17*x.length+14 ≤ machineBudget n := by unfold machineBudget; omega
    simpa [hi, hcheck, n] using r₁.mono hb
  | some y =>
    obtain ⟨a, b, c, t⟩ := y
    have hT₁ := o₁ a b c t hi
    simp only [hi, Option.isSome_some, ite_true, hT₁] at r₁
    obtain ⟨v₂, T₂, r₂, o₂⟩ := phase_cert (InstanceNormalize.output a b c t) w v₁
    cases hc : CertificatePrepare.decode w with
    | none =>
      have hcheck : check x w = false := by simp [check, hi, hc]
      simp only [hc, Option.isSome_none, Bool.false_eq_true, ite_false] at r₂
      have hb : (17*x.length+14)+CertificatePrepare.budget w.length ≤ machineBudget n := by
        unfold machineBudget
        omega
      exact ⟨v₂, T₂, by simpa [hcheck, n] using (r₁.trans r₂).mono hb⟩
    | some cp =>
      obtain ⟨seed, paths⟩ := cp
      have hT₂ := o₂ seed paths hc
      simp only [hc, Option.isSome_some, ite_true, hT₂] at r₂
      obtain ⟨v₃, T₃, r₃, o₃⟩ := phase_seq a b c seed t paths v₂
      have hb₃ := seq_budget_mono (sequence_size hi hc)
      change _ ≤ PathSequence.budget (9*n) at hb₃
      have hprefix := Nat.add_le_add (Nat.add_le_add hb₁ hb₂) hb₃
      cases hp : PathSequence.verify (bitEncode seed) (traces paths) (targets a b c) with
      | none =>
        have hcheck : check x w = false := by simp [check, hi, hc, hp]
        simp only [hp, Option.isSome_none, Bool.false_eq_true, ite_false] at r₃
        have h := (r₁.trans r₂).trans r₃
        refine ⟨v₃, T₃, ?_⟩
        have hb : (17*x.length+14)+CertificatePrepare.budget w.length +
            PathSequence.budget (PathSequence.inputSize (bitEncode seed) (traces paths)
              (targets a b c)) ≤ machineBudget n :=
          hprefix.trans (Nat.le_add_right _ _)
        simpa [hcheck, n] using h.mono hb
      | some k =>
        have hcheck : check x w = decide (k ≤ t) := by simp [check, hi, hc, hp]
        simp only [hp, Option.isSome_some, ite_true] at r₃
        obtain ⟨v₄, r₄⟩ := MoveBudget.run (List.replicate k true) t v₃
        obtain ⟨T₄, hr, _, _⟩ := runLe_embed costLabel costOK r₄ (o₃ k hp)
        have hh : RunLe prog (712*k+(encodeNat t).length+308) ⟨some (.budget .tally), v₃, T₃⟩
            ⟨some (if k ≤ t then .yes else .no), v₄, T₄⟩ := by
          by_cases ht : k ≤ t <;> simpa [costLabel, ht] using hr
        have hnum := budget_tokens hc hp
        have hbin := (instance_size hi).2
        have hb₄ : 712*k+(encodeNat t).length+308 ≤ 713*n+309 := by omega
        have hb : (17*x.length+14)+CertificatePrepare.budget w.length +
            PathSequence.budget (PathSequence.inputSize (bitEncode seed) (traces paths) (targets
              a b c)) +
            (712*k+(encodeNat t).length+308) ≤ machineBudget n := Nat.add_le_add hprefix hb₄
        refine ⟨v₄, T₄, ?_⟩
        simpa [hcheck, n] using (((r₁.trans r₂).trans r₃).trans hh).mono hb

noncomputable abbrev component : Host.Comp where
  K := K
  Γ := Γ
  finΓ k := by
    cases k with
    | cert k => exact CertificatePrepare.component.finΓ k
    | budget k => exact MoveBudget.component.finΓ k
    | _ => infer_instance
  L := Lab
  prog := prog
  ks := Finset.univ.toList
  ks_nodup := Finset.nodup_toList _
  mem_ks := by simp

lemma check_polytime : IsPolyTime (fun q : Bits × Bits => check q.1 q.2) := by
  refine Host.isPolyTime_verifier (c := component) (cX := cx) (cW := cw)
    (gX := id) (gW := id) (start := .inst instStart) (yes := .yes) (no := .no)
    check machinePolynomial (by decide) (by decide) rfl rfl ?_
  intro x w
  obtain ⟨v', T, hr⟩ := run x w false
  let empty : (k : K) → List (Γ k) := fun _ => []
  have hinit : update (update empty cx (x.map id)) cw (w.map id) = init x w := by
    funext k
    cases k with
    | inst k =>
      cases k with
      | outer k => cases k <;> simp [cx, cw, empty, layout, InstanceNormalize.init,
          InstanceNormalize.layout, PairSplit.st]
      | row i k =>
        cases k with
        | nat q => cases q <;> rfl
        | _ => rfl
      | _ => rfl
    | cert k =>
      cases k with
      | bits q =>
        cases q with
        | outer p => cases p <;> simp [cx, cw, empty, layout, CertificatePrepare.init] <;> rfl
        | norm p => cases p with
          | nat q => cases q <;> rfl
          | _ => rfl
        | _ => rfl
      | _ => rfl
    | _ => rfl
  rw [hinit, eval_machinePolynomial]
  exact ⟨v', T, hr⟩

end Cslib.Complexity.PermutationConsensus.BlockMedianInternal.Machine.MainMachine

end

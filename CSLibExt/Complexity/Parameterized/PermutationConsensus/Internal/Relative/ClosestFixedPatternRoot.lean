/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Relative.ClosestPatternContext
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestRepeatDelimited
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Short.ClosestChildFrame
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestPrefixFrames
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.DepthFirst

@[expose] public section

/-! # Initialize a fixed-pattern worklist with all slots unset -/

namespace Cslib.Complexity.ClosestFixedPatternRoot

open Function _root_.Turing MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding

abbrev Fields := ClosestPatternContext.Fields

inductive K | pack (j : ClosestPatternContext.K) | repeat (j : RepeatDelimited.K)
  | child (j : ClosestChildFrame.K) | prefix (j : ClosestPrefixFrames.K)
  deriving DecidableEq, Fintype

inductive Lab | repeat (l : RepeatDelimited.Lab) | child (l : ClosestChildFrame.Lab)
  | turn | pack (l : ClosestPatternContext.Lab) | prefix (l : ClosestPrefixFrames.Lab)
  | done | bad
  deriving DecidableEq, Fintype

def repeatKey : RepeatDelimited.K → K
  | .piece => .pack .marker
  | .count => .pack .slots
  | .output => .child .moved
  | j => .repeat j

def childKey : ClosestChildFrame.K → K
  | .budget => .pack .slots
  | j => .child j

def packKey : ClosestPatternContext.K → K
  | .output => .prefix .context
  | j => .pack j

def repeatEmb : SEmb (fun _ : RepeatDelimited.K => Bool) (fun _ : K => Bool) :=
  ⟨repeatKey, by decide, fun _ => Equiv.refl Bool⟩

def childEmb : SEmb (fun _ : ClosestChildFrame.K => Bool) (fun _ : K => Bool) :=
  ⟨childKey, by decide, fun _ => Equiv.refl Bool⟩

def packEmb : SEmb (fun _ : ClosestPatternContext.K => Bool) (fun _ : K => Bool) :=
  ⟨packKey, by decide, fun _ => Equiv.refl Bool⟩

def prefixEmb : SEmb (fun _ : ClosestPrefixFrames.K => Bool) (fun _ : K => Bool) :=
  ⟨.prefix, fun _ _ h => K.prefix.inj h, fun _ => Equiv.refl Bool⟩

def repeatLab : RepeatDelimited.Lab → Lab
  | .done => .child .copy
  | l => .repeat l

def childLab : ClosestChildFrame.Lab → Lab
  | .done => .turn
  | l => .child l

def packLab : ClosestPatternContext.Lab → Lab
  | .done => .prefix .loop
  | l => .pack l

def prefixLab : ClosestPrefixFrames.Lab → Lab
  | .good => .done
  | .bad => .bad
  | l => .prefix l

def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .repeat l => mapS repeatEmb repeatLab (RepeatDelimited.prog l)
  | .child l => mapS childEmb childLab (ClosestChildFrame.prog l)
  | .turn => moveB (.child .acc) (.prefix .input) some id .turn (.pack .pattern)
  | .pack l => mapS packEmb packLab (ClosestPatternContext.prog l)
  | .prefix l => mapS prefixEmb prefixLab (ClosestPrefixFrames.prog l)
  | .done | .bad => .halt

private lemma repeat_embeds : Embeds repeatEmb repeatLab RepeatDelimited.prog prog := by
  intro l
  cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

private lemma child_embeds : Embeds childEmb childLab ClosestChildFrame.prog prog := by
  intro l
  cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

private lemma pack_embeds : Embeds packEmb packLab ClosestPatternContext.prog prog := by
  intro l
  cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

private lemma prefix_embeds : Embeds prefixEmb prefixLab ClosestPrefixFrames.prog prog := by
  intro l
  cases l <;> exact Or.inl rfl

def st (F : Fields) (slots child : List Bool) (P : ClosestPrefixFrames.K → List Bool) : K →
  List Bool
  | .pack j => ClosestPatternContext.initial F [] j
  | .repeat _ => []
  | .child .moved => slots
  | .child .acc => child
  | .child _ => []
  | .prefix j => P j

def blank : Fields := ⟨[],[],[],[],[],[],[]⟩

def initial (F : Fields) (suffix : List Bool) : K → List Bool := st F [] []
  (ClosestPrefixFrames.initial [] [] suffix)

/- The payload without its shared context or outer worklist frame. -/
def body (F : Fields) (k : ℕ) : List Bool := delimit (RepeatDelimited.bits F.marker k) ++
  List.replicate k true

def root (F : Fields) (k : ℕ) : List Bool := delimit (ClosestPatternContext.bits F ++ body F k)

def time (F : Fields) (k : ℕ) : ℕ :=
  RepeatDelimited.time F.marker.length k + (5*(RepeatDelimited.bits F.marker k).length+3*k+7) +
    ((delimit (body F k)).length+1) + ClosestPatternContext.time F +
    (4*(delimit (body F k)).length+5*(ClosestPatternContext.bits F).length+5)

/- The clock and marker are read in their given formats. The worklist is initialized by one
flushing move, and the seven immutable context fields are consumed into its root payload. -/
theorem run (F : Fields) (k : ℕ) (hSize : F.slots = List.replicate k true) (suffix : List Bool) (v
  : Bool) :
    ∃ w T, RunLe prog (time F k) ⟨some (.repeat .copyFuel),v,initial F suffix⟩
      ⟨some .done,w,T⟩ ∧ T (.prefix .output) = root F k ++ suffix := by
  let pre := ClosestPrefixFrames.initial [] [] suffix
  let rows := RepeatDelimited.bits F.marker k
  let patternRoot := delimit (body F k)
  let S0 := initial F suffix
  let S1 := st F rows [] pre
  let S2 := st F [] patternRoot.reverse pre
  let P3 := ClosestPrefixFrames.initial patternRoot [] suffix
  let S3 := st F [] [] P3
  let P4 := ClosestPrefixFrames.initial patternRoot (ClosestPatternContext.bits F) suffix
  let S4 := st blank [] [] P4
  obtain ⟨w1,h1⟩ := RepeatDelimited.run F.marker k [] v
  have R1 := ClosestValidityTools.embed_to repeat_embeds h1 (s := S0) (q := S1)
    (by intro j; cases j <;> simp [S0,initial,st,repeatEmb,repeatKey,RepeatDelimited.initial,
      RepeatDelimited.st,ClosestPatternContext.initial,hSize])
    (by intro j; cases j <;> simp [S1,rows,st,repeatEmb,repeatKey,RepeatDelimited.result,
      RepeatDelimited.st,ClosestPatternContext.initial,hSize])
    (by
      intro i hi
      cases i with
      | child j => cases j <;> first | rfl | exact (hi .output rfl).elim
      | _ => rfl)
  obtain ⟨w2,h2⟩ := ClosestChildFrame.run rows k [] w1
  have R2 := ClosestValidityTools.embed_to child_embeds h2 (s := S1) (q := S2)
    (by intro j; cases j <;> simp [S1,st,childEmb,childKey,ClosestChildFrame.initial,
      ClosestChildFrame.st,ClosestPatternContext.initial,hSize,cnt])
    (by intro j; cases j <;> simp [S2,patternRoot,body,rows,st,childEmb,childKey,
      ClosestChildFrame.initial,
      ClosestChildFrame.st,ClosestPatternContext.initial,hSize,cnt])
    (by
      intro i hi
      cases i with
      | child j => cases j <;> first | rfl | exact (hi .moved rfl).elim | exact (hi .acc rfl).elim
      | _ => rfl)
  obtain ⟨w3,h3⟩ := ClosestValidityTools.move_run (M := prog) (a := K.child .acc) (b :=
    K.prefix .input)
    (self := .turn) (next := .pack .pattern) rfl (by decide) S2 w2
  have h3' : update (update S2 (.child .acc) []) (.prefix .input) ((S2 (.child .acc)).reverse ++
    S2 (.prefix .input)) = S3 := by
    funext j
    cases j with
    | child b => cases b <;> rfl
    | «prefix» b => cases b <;> simp [S2,S3,P3,pre,st,ClosestPrefixFrames.st]
    | _ => rfl
  rw [h3',show S2 (.child .acc)=patternRoot.reverse from rfl,List.length_reverse] at h3
  obtain ⟨w4,h4⟩ := ClosestPatternContext.run F [] w3
  have hpack (j : ClosestPatternContext.K) (hn : j ≠ .output) : packEmb.e j = .pack j := by
    cases j <;> first | rfl | exact (hn rfl).elim
  have R4 := ClosestValidityTools.embed_to pack_embeds h4 (s := S3) (q := S4)
    (by intro j; cases j <;> simp [S3,st,packEmb,packKey,P3,ClosestPrefixFrames.st,
      ClosestPatternContext.initial])
    (by intro j; cases j <;> simp [S4,st,packEmb,packKey,P4,blank,ClosestPatternContext.initial,
      ClosestPatternContext.result,ClosestPrefixFrames.st])
    (by
      intro i hi
      cases i with
      | pack j =>
        by_cases hj : j = .output
        · subst j; rfl
        · exact (hi j (hpack j hj)).elim
      | «prefix» j => cases j <;> first | rfl | exact (hi .output rfl).elim
      | child j => cases j <;> rfl
      | «repeat» => rfl)
  obtain ⟨w5,h5⟩ := ClosestPrefixFrames.run [body F k] (ClosestPatternContext.bits F) suffix w4
  have hS4 : Agree prefixEmb (ClosestPrefixFrames.initial (DepthFirst.frames [body F k])
      (ClosestPatternContext.bits F) suffix) S4 := by
    intro j
    cases j <;> simp [S4,st,prefixEmb,P4,patternRoot,ClosestPrefixFrames.st,DepthFirst.frames]
  obtain ⟨T,ht,ha,_⟩ := runLe_embed prefixLab prefix_embeds h5 hS4
  have ht' : T (.prefix .output) = root F k ++ suffix := by
    simpa [prefixEmb,root,ClosestPrefixFrames.st,DepthFirst.frames] using ha .output
  refine ⟨w5,T,((((R1.trans R2).trans h3).trans R4).trans ht).mono ?_,ht'⟩
  unfold time
  simp [body,patternRoot,rows,DepthFirst.frames]
  omega

end Cslib.Complexity.ClosestFixedPatternRoot

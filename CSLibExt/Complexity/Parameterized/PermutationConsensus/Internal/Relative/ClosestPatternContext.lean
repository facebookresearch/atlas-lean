/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestFrameSeries
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestValidityTools
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

/-! # Prepare the invariant context of a fixed-pattern worklist -/

namespace Cslib.Complexity.ClosestPatternContext

open Function _root_.Turing MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolynomialEncoding

/- The data shared across all partial labelings of one support pattern. -/
structure Fields where
  pattern : List Bool
  targets : List Bool
  marker : List Bool
  realDegree : List Bool
  slots : List Bool
  ambientDegree : List Bool
  radius : List Bool

/- Logical context, with complete delimiter frames in the parser's fixed order. -/
def bits (F : Fields) : List Bool :=
  delimit F.pattern ++ delimit F.targets ++ delimit F.marker ++ delimit F.realDegree ++
    delimit F.slots ++ delimit F.ambientDegree ++ delimit F.radius

/- Sum of the unframed part lengths. -/
def size (F : Fields) : ℕ := F.pattern.length + F.targets.length + F.marker.length +
  F.realDegree.length + F.slots.length + F.ambientDegree.length + F.radius.length

inductive K | pattern | targets | marker | realDegree | slots | ambientDegree | radius | rev |
  output
  deriving DecidableEq

instance : Fintype K := Fintype.ofList
  [.pattern,.targets,.marker,.realDegree,.slots,.ambientDegree,.radius,.rev,.output]
  (by intro k; cases k <;> decide)

inductive Lab | pattern | targets | marker | realDegree | slots | ambientDegree | radius | flush |
  done
  deriving DecidableEq

instance : Fintype Lab := Fintype.ofList
  [.pattern,.targets,.marker,.realDegree,.slots,.ambientDegree,.radius,.flush,.done]
  (by intro l; cases l <;> decide)

def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .pattern => emitFrame .pattern .rev some id .pattern .targets
  | .targets => emitFrame .targets .rev some id .targets .marker
  | .marker => emitFrame .marker .rev some id .marker .realDegree
  | .realDegree => emitFrame .realDegree .rev some id .realDegree .slots
  | .slots => emitFrame .slots .rev some id .slots .ambientDegree
  | .ambientDegree => emitFrame .ambientDegree .rev some id .ambientDegree .radius
  | .radius => emitFrame .radius .rev some id .radius .flush
  | .flush => moveB .rev .output some id .flush .done
  | .done => .halt

/- A finite chain consumes the seven context fields and emits their delimiter frames. -/
def keys : List K := [.pattern,.targets,.marker,.realDegree,.slots,.ambientDegree,.radius]

private lemma hSeries : FrameSeries prog K.rev .pattern .flush keys := by
  unfold keys
  refine .cons rfl (by decide) (by decide) ?_
  refine .cons rfl (by decide) (by decide) ?_
  refine .cons rfl (by decide) (by decide) ?_
  refine .cons rfl (by decide) (by decide) ?_
  refine .cons rfl (by decide) (by decide) ?_
  refine .cons rfl (by decide) (by decide) ?_
  exact .cons rfl (by decide) (by decide) (.nil _)

def initial (F : Fields) (suffix : List Bool) : K → List Bool
  | .pattern => F.pattern
  | .targets => F.targets
  | .marker => F.marker
  | .realDegree => F.realDegree
  | .slots => F.slots
  | .ambientDegree => F.ambientDegree
  | .radius => F.radius
  | .output => suffix
  | .rev => []

def result (F : Fields) (suffix : List Bool) : K → List Bool := update (fun _ => []) .output (bits
  F ++ suffix)

def time (F : Fields) : ℕ := 3 * size F + 15

/- On return only the exact forward context and the old output suffix remain. -/
theorem run (F : Fields) (suffix : List Bool) (v : Bool) :
    ∃ w, RunLe prog (time F) ⟨some .pattern,v,initial F suffix⟩ ⟨some .done,w,result F suffix⟩ := by
  obtain ⟨w,U,hr,hrev,hclear,hrest⟩ := hSeries.run (initial F suffix) v
  have hbits : seriesBits (initial F suffix) keys = bits F := by
    simp only [seriesBits,keys,List.flatMap_cons,List.flatMap_nil, List.append_nil,
      initial,bits,List.append_assoc]
  have ht : seriesTime (initial F suffix) keys = size F + 7 := by
    simp only [seriesTime, keys,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,initial,size]
    omega
  rw [ht] at hr
  have hR : U K.rev = (bits F).reverse := by
    simpa only [hbits,initial,List.append_nil] using hrev
  have hO : U K.output = suffix := hrest _ (by decide) (by decide)
  obtain ⟨z,hf⟩ := ClosestValidityTools.move_run (M := prog) (a := K.rev) (b := K.output)
    (self := .flush) (next := .done) rfl (by decide) U w
  have he : update (update U K.rev []) K.output ((U K.rev).reverse++U K.output) = result F suffix
    := by
    funext q
    cases q with
    | rev => rfl
    | output => simp only [update_self,hR,List.reverse_reverse,hO,result]
    | _ => exact hclear _ (by decide)
  rw [he,hR,List.length_reverse] at hf
  have hLen : (bits F).length = 2 * size F + 7 := by
    simp only [bits,size,List.length_append,length_delimit]
    omega
  exact ⟨z,(hr.trans hf).mono (by unfold time; omega)⟩

/- Reuse the same tape assembly without copying the context at the call boundary. -/
theorem run_embedded {J A : Type} [DecidableEq J] {Γ : J → Type}
    (E : SEmb (fun _ : K => Bool) Γ) (φ : Lab → A) {M : A → TM2.Stmt Γ A Bool}
    (he : Embeds E φ prog M) (F : Fields) (suffix : List Bool) (v : Bool) (S : ∀ j, List (Γ j))
    (hS : Agree E (initial F suffix) S) :
    ∃ w T, RunLe M (time F) ⟨some (φ .pattern),v,S⟩ ⟨some (φ .done),w,T⟩ ∧
      Agree E (result F suffix) T ∧ Frame E S T := by
  obtain ⟨w,hr⟩ := run F suffix v
  obtain ⟨T,ht,ha,hf⟩ := runLe_embed φ he hr hS
  exact ⟨w,T,ht,ha,hf⟩

end Cslib.Complexity.ClosestPatternContext

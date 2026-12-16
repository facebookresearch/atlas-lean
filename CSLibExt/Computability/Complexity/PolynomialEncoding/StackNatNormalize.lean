/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackWords
public import CSLibExt.Computability.Complexity.PolynomialEncoding.NormalizeRun

/-!
# Normalizing a binary natural in a stack subprogram

This embeds the existing total binary-payload normalizer in a caller's stacks.
Correctness holds for every raw payload, not just a canonical natural word.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open StackProgram.Code.Partial
open FramedCNF

variable {K : Type} [DecidableEq K]

-- Assign the normalizer's three stacks to distinct caller stacks.
def normalizeEmbedding (src dst tmp : K) (hab : src ≠ dst) (hat : src ≠ tmp)
    (hbt : dst ≠ tmp) : SEmb (fun _ : NormalizeMachine.K => Bool) (fun _ : K => Bool) where
  e
    | .input => src
    | .buffer => tmp
    | .output => dst
  inj := by
    intro a b h
    cases a <;> cases b <;> simp_all
  ι _ := Equiv.refl Bool

/-- **Normalize a raw binary natural word.**
Normalize the source word, prepend its result to the destination, and leave the
third stack empty.

Source: introduced here. -/
def normalizeWord (src dst tmp : K) (hab : src ≠ dst) (hat : src ≠ tmp) (hbt : dst ≠ tmp) :
    Program K Unit where
  Lab := NormalizeMachine.Lab
  start := .read none
  prog pc ret l := mapS (normalizeEmbedding src dst tmp hab hat hbt)
    (fun x => match x with | .done => ret (some ()) | x => pc x) (NormalizeMachine.prog l)

/-- **Linear-time normalization with the original decoder.**
Normalization has a linear bound in the input's bit length. Its output uses the
same total decoder as the canonical binary natural codec.

Source: derived here. -/
theorem normalizeWord_run (a b t : K) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)
    (S : Store K) (ht : S t = []) :
    Works (normalizeWord a b t hab hat hbt) (2 * (S a).length + 3) S
      (some ((), setTwo S a b [] (normalizeNat (S a) ++ S b))) := by
  intro L M pc ret hp v
  let E := normalizeEmbedding a b t hab hat hbt
  let dest (l : NormalizeMachine.Lab) := match l with | .done => ret (some ()) | l => pc l
  have hm : Embeds E dest NormalizeMachine.prog M := by
    intro l
    cases l with
    | done => exact Or.inr rfl
    | copy => exact Or.inl (hp .copy)
    | read r => exact Or.inl (hp (.read r))
  have hagree : Agree E (NormalizeMachine.st (S a) [] (S b)) S := by
    intro k
    cases k <;> simp [E, normalizeEmbedding, NormalizeMachine.st, ht]
  obtain ⟨vr, hr⟩ := normalizeNat_run_frame (S a) (S b) v
  obtain ⟨T, hrun, hT, hOutside⟩ := runLe_embed dest hm hr hagree
  have hstate : T = setTwo S a b [] (normalizeNat (S a) ++ S b) := by
    funext k
    by_cases ka : k = a
    · subst k
      simpa [E, normalizeEmbedding, NormalizeMachine.st, setTwo, hab] using
        (hT NormalizeMachine.K.input).symm
    by_cases kb : k = b
    · subst k
      simpa [E, normalizeEmbedding, NormalizeMachine.st, setTwo] using
        (hT NormalizeMachine.K.output)
    by_cases kt : k = t
    · subst k
      simpa [E, normalizeEmbedding, NormalizeMachine.st, setTwo, ka, kb, ht] using
        (hT NormalizeMachine.K.buffer).symm
    have hx : ∀ j, E.e j ≠ k := by
      intro j
      cases j with
      | input => exact Ne.symm ka
      | buffer => exact Ne.symm kt
      | output => exact Ne.symm kb
    simpa [setTwo, ka, kb] using hOutside k hx
  rw [hstate] at hrun
  exact ⟨some (), _, vr, hrun, rfl⟩

end Cslib.Complexity.PolynomialEncoding.StackWords

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Relative.ClosestFixedPatternHost
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Relative.ClosestPatternContext
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Relative.CompletePatternLeaf
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Relative.ClosestLazyEnumControl

@[expose] public section

/-! # Parse the immutable context of a complete pattern leaf -/

namespace Cslib.Complexity.CompletePatternCallContext

open Turing Function Computability MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PermutationConsensus.ClosestSearch
open PermutationOrbitMinimum (table unary)

/- Exactly the five leaf-specific context payloads, in wire order. -/
inductive Field | targets | marker | real | ambient | radius
  deriving DecidableEq

instance : Fintype Field := Fintype.ofList [.targets, .marker, .real, .ambient, .radius]
  (by intro f; cases f <;> decide)

/- Fixed context fields on the canonical domain. -/
def fields (n k rad : ℕ) (qs : List (Equiv.Perm (Fin n))) : Field → List Bool
  | .targets => bitEncode (qs.map PermutationPaddedDistance.values)
  | .marker => bitEncode n
  | .real => unary n
  | .ambient => unary (n + k)
  | .radius => unary rad

/- Five self-delimiting fields; no extra outer frame. -/
def bits (D : Field → List Bool) : List Bool :=
  delimit (D .targets) ++ delimit (D .marker) ++ delimit (D .real) ++
    delimit (D .ambient) ++ delimit (D .radius)

/- Canonical opaque context for the lazy enumerator. -/
def context (n k rad : ℕ) (qs : List (Equiv.Perm (Fin n))) : List Bool := bits (fields n k rad qs)

/- The root writer expects the preserved context plus the current eligible pattern and `k`. -/
def rootFields {n k : ℕ} (a : Equiv.Perm (Fin k)) (rad : ℕ)
    (qs : List (Equiv.Perm (Fin n))) : ClosestPatternContext.Fields :=
  ⟨table a, fields n k rad qs .targets, fields n k rad qs .marker, fields n k rad qs .real,
    unary k, fields n k rad qs .ambient, fields n k rad qs .radius⟩

/- The root packer's context words coincide with the fixed-pattern parser's context. -/
theorem rootFields_bits {n k : ℕ} (a : Equiv.Perm (Fin k)) (rad : ℕ)
    (qs : List (Equiv.Perm (Fin n))) :
    ClosestPatternContext.bits (rootFields a rad qs) = ClosestPartialLabels.context a rad qs := by
  rw [ClosestPartialLabels.context_eq_frames]
  rfl

/- Preserve the context while parsing a scan copy into disjoint fields. -/
inductive K | source | scan | temp | field (f : Field)
  deriving DecidableEq, Fintype

/- Each successful PairSplit advances to the next of the five fields. -/
inductive Lab | copy | back | split (f : Field) (l : PairSplit.Lab) | done | bad
  deriving DecidableEq, Fintype

def keys (f : Field) : ClosestValidityTools.SplitKeys K :=
  ⟨.scan, .field f, .temp, by simp, by decide, by simp⟩

def next : Field → Lab
  | .targets => .split .marker .read
  | .marker => .split .real .read
  | .real => .split .ambient .read
  | .ambient => .split .radius .read
  | .radius => .done

def redirect (f : Field) : PairSplit.Lab → Lab
  | .good => next f
  | .bad => .bad
  | l => .split f l

/- Concrete parser, using the pinned copy and pair-splitting operations. -/
def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .copy => moveB .source .temp some id .copy .back
  | .back => splitB .temp .source .scan some id id .back (.split .targets .read)
  | .split f l => mapS (keys f).emb (redirect f) (PairSplit.prog l)
  | .done | .bad => .halt

private theorem embeds_split (f : Field) :
    Embeds (keys f).emb (redirect f) PairSplit.prog prog := by
  intro l
  cases l with
  | read | copy => exact .inl rfl
  | good | bad => exact .inr rfl

/- Source, remaining scan suffix, and exact contents of the five destinations. -/
def st (src tail : List Bool) (D : Field → List Bool) : K → List Bool
  | .source => src
  | .scan => tail
  | .temp => []
  | .field f => D f

private theorem copy_run (x : List Bool) (v : Bool) :
    RunLe prog (2 * x.length + 2) ⟨some .copy, v, st x [] (fun _ => [])⟩
      ⟨some (.split .targets .read), false, st x x (fun _ => [])⟩ := by
  let S := st x [] (fun _ => [])
  have r := ClosestValidityTools.copy_run (M := prog) (a := .source) (b := .scan) (t := .temp)
    (first := .copy) (second := .back) (next := .split .targets .read)
    rfl rfl (by decide) (by decide) (by decide) S v rfl
  have he : update S .scan (S .source ++ S .scan) = st x x (fun _ => []) := by
    funext j
    cases j <;> simp [S, st]
  rwa [he] at r

private theorem one (f : Field) (x p r : List Bool) (D : Field → List Bool) (v : Bool)
    (h : D f = []) :
    ∃ w, RunLe prog (2 * p.length + 2) ⟨some (.split f .read), v, st x (delimit p ++ r) D⟩
      ⟨some (next f), w, st x r (update D f p)⟩ := by
  let S := st x (delimit p ++ r) D
  obtain ⟨w, hr⟩ := ClosestValidityTools.split_run (keys f) (redirect f) (embeds_split f)
    p r S v rfl rfl
  have he : update (update S (keys f).src r) (keys f).dst (p ++ S (keys f).dst) =
      st x r (update D f p) := by
    funext j
    cases j with
    | source | scan | temp => simp [keys, S, st]
    | field j => by_cases hj : j = f <;> simp [keys, S, st, h, hj]
  rw [he] at hr
  exact ⟨w, hr⟩

/- Parse all five canonical fields, leaving the input unchanged and scan scratch empty. -/
theorem run (D : Field → List Bool) (v : Bool) :
    ∃ w, RunLe prog (3 * (bits D).length + 7) ⟨some .copy, v, st (bits D) [] (fun _ => [])⟩
      ⟨some .done, w, st (bits D) [] D⟩ := by
  let x := bits D
  let Ra := delimit (D .radius)
  let Am := delimit (D .ambient) ++ Ra
  let Re := delimit (D .real) ++ Am
  let Ma := delimit (D .marker) ++ Re
  let S₀ : Field → List Bool := fun _ => []
  let S₁ := update S₀ .targets (D .targets)
  let S₂ := update S₁ .marker (D .marker)
  let S₃ := update S₂ .real (D .real)
  let S₄ := update S₃ .ambient (D .ambient)
  let S₅ := update S₄ .radius (D .radius)
  have h₀ := copy_run x v
  obtain ⟨w₁, h₁⟩ := one .targets x (D .targets) Ma S₀ false rfl
  obtain ⟨w₂, h₂⟩ := one .marker x (D .marker) Re S₁ w₁ rfl
  obtain ⟨w₃, h₃⟩ := one .real x (D .real) Am S₂ w₂ rfl
  obtain ⟨w₄, h₄⟩ := one .ambient x (D .ambient) Ra S₃ w₃ rfl
  obtain ⟨w₅, h₅⟩ := one .radius x (D .radius) [] S₄ w₄ rfl
  have he : S₅ = D := by funext j; cases j <;> rfl
  have hRa : Ra = delimit (D .radius) ++ [] := (List.append_nil _).symm
  change RunLe prog (2 * (D .radius).length + 2)
    ⟨some (.split .radius .read), w₄, st x (delimit (D .radius) ++ []) S₄⟩
    ⟨some .done, w₅, st x [] S₅⟩ at h₅
  rw [he, ← hRa] at h₅
  have hx : x = delimit (D .targets) ++ Ma := by
    simp [x, bits, Ma, Re, Am, Ra, List.append_assoc]
  have hs : st x x S₀ = st x (delimit (D .targets) ++ Ma) S₀ := by
    conv_lhs => arg 2; rw [hx]
  rw [hs] at h₀
  have h := ((((h₀.trans h₁).trans h₂).trans h₃).trans h₄).trans h₅
  refine ⟨w₅, h.mono ?_⟩
  simp only [x, bits, List.length_append, length_delimit]
  omega

end Cslib.Complexity.CompletePatternCallContext

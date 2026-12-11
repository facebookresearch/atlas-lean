/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.ClosestWord
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Tables.PermutationIdentityTable
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

/-! # Anchor and rotation primitives for successor tables -/

namespace Cslib.Complexity.PermutationSuccessorSeed

open Turing Function Computability MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PermutationConsensus.ClosestSearch (permWord)
open PermutationOrbitMinimum (table unary)

/- The positive permutation lifts to zero-based degree `n + 1` by fixing zero. -/
def anchor {n : ℕ} (p : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  (finSuccEquiv n).symm.permCongr p.optionCongr

/- The anchor table's entries are zero followed by the positive one-line row. -/
theorem anchor_entries {n : ℕ} (p : Equiv.Perm (Fin n)) :
    (List.ofFn fun i => (anchor p i).val) = 0 :: permWord p := by
  rw [List.ofFn_succ]
  simp [anchor, Equiv.permCongr_apply, Equiv.optionCongr_apply, permWord]

/- The frame for zero is just `false`; no payload is inserted and the old row is unchanged. -/
theorem table_anchor {n : ℕ} (p : Equiv.Perm (Fin n)) :
    table (anchor p) = false :: bitEncode (permWord p) := by
  rw [table, anchor_entries]
  rfl

/- Exact anchoring in any homogeneous host with a pinned copy pass followed by a push. -/
theorem anchor_run {K A : Type} [DecidableEq K]
    {M : A → TM2.Stmt (fun _ : K => Bool) A Bool}
    {a b t : K} {first second push next : A}
    (h₁ : M first = moveB a t some id first second)
    (h₂ : M second = splitB t a b some id id second push)
    (h₃ : M push = .push b (fun _ => false) (.goto fun _ => next))
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)
    {n : ℕ} (p : Equiv.Perm (Fin n)) (S : K → List Bool) (v : Bool)
    (hS : S a = bitEncode (permWord p)) (hB : S b = []) (hT : S t = []) :
    RunLe M (2 * (bitEncode (permWord p)).length + 3) ⟨some first, v, S⟩
      ⟨some next, false, update S b (table (anchor p))⟩ := by
  have hr := ClosestValidityTools.copy_run h₁ h₂ hab hat hbt S v hT
  rw [hS, hB, List.append_nil] at hr
  have hp : Run M 1 ⟨some push, false, update S b (bitEncode (permWord p))⟩
      ⟨some next, false, update S b (table (anchor p))⟩ := by
    apply Run.single
    simp [h₃, TM2.stepAux, table_anchor, update_idem]
  exact (hr.trans (hp.le le_rfl)).mono (by omega)

/- A convenient uniform size bound for all tables of a given degree. -/
theorem table_length_le {n : ℕ} (p : Equiv.Perm (Fin n)) :
    (table p).length ≤ n * (2 * n + 1) := by
  have h : PermutationTableCompose.encodeRow (List.ofFn p) = table p := by
    simp [PermutationTableCompose.encodeRow, table, List.map_ofFn, Function.comp_def]
  have ht := PermutationTableCompose.encodeRow_length_le (List.ofFn p)
  rwa [h, List.length_ofFn] at ht

/- The positive tail of the degree `n + 1` identity table. -/
def positive (n : ℕ) : List ℕ := List.ofFn fun i : Fin n => i.val + 1

theorem identity_table {n : ℕ} :
    table (Equiv.refl (Fin (n + 1))) = false :: bitEncode (positive n) := by
  unfold table
  rw [List.ofFn_succ]
  rfl

/- The standard finite cyclic rotation is `[1, …, n, 0]`, including the singleton case. -/
theorem rotation_table (n : ℕ) :
    table (finRotate (n + 1)) = bitEncode (positive n) ++ [false] := by
  have h : (List.ofFn fun i => (finRotate (n + 1) i).val) = positive n ++ [0] := by
    rw [List.ofFn_succ_last]
    simp only [finRotate_last, Fin.val_zero]
    congr 1
    apply congrArg List.ofFn
    funext i
    exact congrArg Fin.val (finRotate_of_lt i.isLt)
  rw [table, h]
  change (((positive n ++ [0]).map bitEncode).map delimit).flatten = _
  rw [List.map_append, List.map_append, List.flatten_append]
  rfl

namespace Rotation

/- Identity generator, reversing buffer, and rotation output. -/
inductive K | identity (k : PermutationIdentityTable.K) | temp | output
  deriving DecidableEq, Fintype

/- Rotate the identity by moving its first frame behind the positive suffix. -/
inductive Lab | identity (l : PermutationIdentityTable.Lab) | seed | reverse | restore | done
  deriving DecidableEq, Fintype

/- Unary degree input. -/
abbrev degree : K := .identity .degree

abbrev idOut : K := .identity .output

/- Embed the identity generator on its own stacks. -/
def emb : SEmb (fun _ : PermutationIdentityTable.K => Bool) (fun _ : K => Bool) where
  e := .identity
  inj _ _ h := K.identity.inj h
  ι _ := Equiv.refl Bool

/- Proceed to the rotation after constructing the identity. -/
def redirect : PermutationIdentityTable.Lab → Lab
  | .done => .seed
  | l => .identity l

/- Produce the canonical rotation without touching an output suffix. -/
def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .identity l => mapS emb redirect (PermutationIdentityTable.prog l)
  | .seed => .pop idOut (fun v _ => v) <| .push .output (fun _ => false) <| .goto fun _ => .reverse
  | .reverse => moveB idOut .temp some id .reverse .restore
  | .restore => moveB .temp .output some id .restore .done
  | .done => .halt

private theorem embeds : Embeds emb redirect PermutationIdentityTable.prog prog := by
  intro l
  cases l with
  | done => exact .inr rfl
  | init | restore | loop | copyKey | restoreKey | emit | inc | back | clearKey | flush =>
    exact .inl rfl

/- Exact rotation workspace. Only the subcomponent's degree and output can be populated. -/
def st (m : ℕ) (word tmp out : List Bool) : K → List Bool
  | .identity k => PermutationIdentityTable.boundary m word k
  | .temp => tmp
  | .output => out

/- Rotation starts with a unary degree and an optional output suffix. -/
def boundary (m : ℕ) (out : List Bool) : K → List Bool := st m [] [] out

private theorem rotate_run (m : ℕ) (tail out : List Bool) (v : Bool) :
    ∃ w, RunLe prog (2 * tail.length + 3)
      ⟨some .seed, v, st m (false :: tail) [] out⟩
      ⟨some .done, w, boundary m (tail ++ false :: out)⟩ := by
  let S := st m tail [] (false :: out)
  have r₀ : Run prog 1 ⟨some .seed, v, st m (false :: tail) [] out⟩
      ⟨some .reverse, v, S⟩ := by
    apply Run.single
    have h : TM2.stepAux (prog .seed) v (st m (false :: tail) [] out) =
        ⟨some .reverse, v, update (update (st m (false :: tail) [] out) idOut tail)
          .output (false :: out)⟩ := rfl
    rw [h]
    congr 1
    funext k
    cases k with
    | temp | output => rfl
    | identity k => cases k <;> rfl
  obtain ⟨w, T, hr, ha, ht, hb, hk⟩ := Host.move2_run (M := prog)
    (a := idOut) (t := .temp) (b := .output) (d := some) (gt := id) (dt := some) (g := id)
    (l₁ := .reverse) (l₂ := .restore) (l₃ := .done) rfl rfl
    (by decide) (by decide) (by decide) (fun _ => rfl) tail tail [] v S
    (by simp [S, st, PermutationIdentityTable.boundary, PermutationIdentityTable.st]) rfl rfl rfl
  have hT : T = boundary m (tail ++ false :: out) := by
    funext k
    cases k with
    | temp => exact ht
    | output => simpa [S, st, boundary] using hb
    | identity k => cases k with
      | output => exact ha
      | degree | clock | key | temp | value | acc => exact hk _ (by decide) (by decide) (by decide)
  rw [hT] at hr
  exact ⟨w, (r₀.trans hr).le (by omega)⟩

/- Identity generation plus a linear transfer of the identity's positive tail. -/
def time (m : ℕ) : ℕ := PermutationIdentityTable.time m + 2 * (m * (2 * m + 1)) + 3

/- Canonical `finRotate` from unary positive degree, with exact preserved degree and suffix. -/
theorem run_append (n : ℕ) (out : List Bool) (v : Bool) :
    ∃ w, RunLe prog (time (n + 1)) ⟨some (.identity .init), v, boundary (n + 1) out⟩
      ⟨some .done, w, boundary (n + 1) (table (finRotate (n + 1)) ++ out)⟩ := by
  let m := n + 1
  let word := table (Equiv.refl (Fin m))
  obtain ⟨u, hId⟩ := PermutationIdentityTable.run m v
  have h₁ := ClosestValidityTools.embed_to (M := prog) embeds hId
    (s := st m [] [] out) (q := st m word [] out)
    (fun _ => (List.map_id _).symm) (fun _ => (List.map_id _).symm) (by
      intro k hk
      cases k with
      | identity j => exact False.elim (hk j rfl)
      | temp | output => rfl)
  obtain ⟨w, h₂⟩ := rotate_run m (bitEncode (positive n)) out u
  have hWord : word = false :: bitEncode (positive n) := identity_table
  rw [← hWord] at h₂
  have hRot : bitEncode (positive n) ++ false :: out = table (finRotate (n + 1)) ++ out := by
    rw [rotation_table, List.append_assoc]
    rfl
  rw [hRot] at h₂
  have hLen := table_length_le (Equiv.refl (Fin m))
  change word.length ≤ _ at hLen
  rw [hWord, List.length_cons] at hLen
  refine ⟨w, (h₁.trans h₂).mono ?_⟩
  change PermutationIdentityTable.time m + (2 * (bitEncode (positive n)).length + 3) ≤
    PermutationIdentityTable.time m + 2 * (m * (2 * m + 1)) + 3
  omega

/- No output suffix is needed to construct a fresh rotation table. -/
theorem run (n : ℕ) (v : Bool) :
    ∃ w, RunLe prog (time (n + 1)) ⟨some (.identity .init), v, boundary (n + 1) []⟩
      ⟨some .done, w, boundary (n + 1) (table (finRotate (n + 1)))⟩ := by
  simpa only [List.append_nil] using run_append n [] v

end Rotation

end Cslib.Complexity.PermutationSuccessorSeed

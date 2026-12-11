/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Tables.PermutationSuccessorSeed
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.ClosestBlockRelative
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

/-! # Append fixed-point frames to a canonical permutation table -/

namespace Cslib.Complexity.PermutationFixedPadding

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open PermutationOrbitMinimum (table unary)

/- The extended permutation acts on the original segment and fixes the new suffix. -/
noncomputable def padded {n : ℕ} (q : Equiv.Perm (Fin n)) (k : ℕ) : Equiv.Perm (Fin (n + k)) :=
  q.viaEmbedding (Fin.castAddEmb k)

/- The new fixed labels, listed in increasing order. -/
def suffixValues (n k : ℕ) : List ℕ := List.ofFn fun i : Fin k => n + i.val

def prefixValues (n : ℕ) : List ℕ := List.ofFn (fun i : Fin n => i.val)

private theorem encode_append (xs ys : List ℕ) :
    bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
  change (((xs ++ ys).map bitEncode).map delimit).flatten = _
  rw [List.map_append, List.map_append, List.flatten_append]
  rfl

/- Appending the suffix identity frames gives the canonical table of the padded permutation. -/
theorem table_padded {n : ℕ} (q : Equiv.Perm (Fin n)) (k : ℕ) :
    table (padded q k) = table q ++ bitEncode (suffixValues n k) := by
  have h₁ (i : Fin n) : padded q k (Fin.castAdd k i) = Fin.castAdd k (q i) :=
    Equiv.Perm.viaEmbedding_apply q (Fin.castAddEmb k) i
  have h₂ (j : Fin k) : padded q k (Fin.natAdd n j) = Fin.natAdd n j := by
    apply Equiv.Perm.viaEmbedding_apply_of_notMem
    rintro ⟨i, hi⟩
    have h := congrArg Fin.val hi
    change i.val = n + j.val at h
    have hs := i.isLt
    omega
  rw [table, List.ofFn_add]
  change bitEncode ((List.ofFn fun i => (padded q k (Fin.castAdd k i)).val) ++
    List.ofFn fun i => (padded q k (Fin.natAdd n i)).val) = _
  simp only [h₁, h₂, Fin.val_castAdd, Fin.val_natAdd, encode_append]
  rfl

private theorem identity_split (n k : ℕ) :
    table (Equiv.refl (Fin (n + k))) =
      bitEncode (prefixValues n) ++ bitEncode (suffixValues n k) := by
  rw [table, List.ofFn_add, ← encode_append]
  rfl

/- Inputs, a skip clock, a reusable buffer, output, and the identity generator. -/
inductive K | row | prefixDegree | clock | temp | output | identity (i : PermutationIdentityTable.K)
  deriving DecidableEq, Fintype

/- Generate the ambient identity, skip its prefix, and prepend the preserved source table. -/
inductive Lab | identity (i : PermutationIdentityTable.Lab) | copyClock | backClock | skip | block
  | discard | moveSuffix | backSuffix | copyRow | backRow | done | bad
  deriving DecidableEq, Fintype

abbrev idOut : K := .identity .output

def emb : SEmb (fun _ : PermutationIdentityTable.K => Bool) (fun _ : K => Bool) where
  e := .identity
  inj _ _ h := K.identity.inj h
  ι _ := Equiv.refl Bool

def redirect : PermutationIdentityTable.Lab → Lab
  | .done => .copyClock
  | l => .identity l

/- Concrete padding program; the original table is never modified at the boundary. -/
def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .identity l => mapS emb redirect (PermutationIdentityTable.prog l)
  | .copyClock => moveB .prefixDegree .temp some id .copyClock .backClock
  | .backClock => splitB .temp .prefixDegree .clock some id id .backClock .skip
  | .skip => .peek .clock (fun _ o => o.isSome) <| .branch id
      (.pop .clock (fun s _ => s) (.goto fun _ => .block)) (.goto fun _ => .moveSuffix)
  | .block => FramedCNF.Block.read idOut .temp some id .block .discard .bad
  | .discard => cleanS [.temp] .discard .skip
  | .moveSuffix => moveB idOut .temp some id .moveSuffix .backSuffix
  | .backSuffix => moveB .temp .output some id .backSuffix .copyRow
  | .copyRow => moveB .row .temp some id .copyRow .backRow
  | .backRow => splitB .temp .row .output some id id .backRow .done
  | .done | .bad => .halt

private theorem embeds : Embeds emb redirect PermutationIdentityTable.prog prog := by
  intro l
  cases l with
  | done => exact .inr rfl
  | init | restore | loop | copyKey | restoreKey | emit | inc | back | clearKey | flush =>
    exact .inl rfl

/- Exact input and work layout. The ambient degree lives inside the identity component. -/
def st (row : List Bool) (n m : ℕ) (clock word tmp out : List Bool) : K → List Bool
  | .row => row
  | .prefixDegree => unary n
  | .clock => clock
  | .temp => tmp
  | .output => out
  | .identity j => PermutationIdentityTable.boundary m word j

/- The caller provides unary `n` and unary `n+k`, not a binary stopping index. -/
def boundary {n : ℕ} (q : Equiv.Perm (Fin n)) (k : ℕ) (out : List Bool) : K → List Bool :=
  st (table q) n (n + k) [] [] [] out

private theorem init_run (row : List Bool) (n m : ℕ) (out : List Bool) (v : Bool) :
    RunLe prog (PermutationIdentityTable.time m + (2 * n + 2))
      ⟨some (.identity .init), v, st row n m [] [] [] out⟩
      ⟨some .skip, false, st row n m (unary n) (table (Equiv.refl (Fin m))) [] out⟩ := by
  let word := table (Equiv.refl (Fin m))
  let S := st row n m [] word [] out
  obtain ⟨w, hr⟩ := PermutationIdentityTable.run m v
  have h₁ := ClosestValidityTools.embed_to (M := prog) embeds hr
    (s := st row n m [] [] [] out) (q := S)
    (fun _ => (List.map_id _).symm) (fun _ => (List.map_id _).symm) (by
      intro j hj
      cases j with
      | identity k => exact False.elim (hj k rfl)
      | row | prefixDegree | clock | temp | output => rfl)
  have h₂ := ClosestValidityTools.copy_run (M := prog) (first := .copyClock)
    (second := .backClock) (next := .skip) (a := .prefixDegree) (b := .clock) (t := .temp)
    rfl rfl (by decide) (by decide) (by decide) S w rfl
  have he : update S .clock (S .prefixDegree ++ S .clock) = st row n m (unary n) word [] out := by
    funext j
    cases j <;> simp [S, st]
  rw [he, show (S .prefixDegree).length = n from List.length_replicate] at h₂
  exact h₁.trans h₂

private theorem skip_one (row payload tail out : List Bool) (n m r : ℕ) (v : Bool) :
    RunLe prog (3 * (delimit payload).length)
      ⟨some .skip, v, st row n m (unary (r + 1)) (delimit payload ++ tail) [] out⟩
      ⟨some .skip, false, st row n m (unary r) tail [] out⟩ := by
  let S := st row n m (unary r) (delimit payload ++ tail) [] out
  have h₁ : Run prog 1
      ⟨some .skip, v, st row n m (unary (r + 1)) (delimit payload ++ tail) [] out⟩
      ⟨some .block, true, S⟩ := by
    apply Run.single
    simp only [prog, TM2.stepAux, S, st, List.replicate_succ, List.head?_cons,
      Option.isSome_some, id_eq, Bool.cond_true, List.tail_cons]
    congr 1
    funext j
    cases j <;> rfl
  obtain ⟨T, h₂, hi, ht, hf⟩ := FramedCNF.Block.run_delimit (M := prog) (a := idOut)
    (b := .temp) (d := some) (g := id) (self := .block) (good := .discard) (bad := .bad)
    rfl (by decide) id (fun _ => rfl) payload tail true S (by simp [S, st,
      PermutationIdentityTable.boundary, PermutationIdentityTable.st])
  let U := st row n m (unary r) tail payload.reverse out
  have hu : T = U := by
    funext j
    cases j with
    | temp => simpa [S, U, st] using ht
    | identity j => cases j with
      | output => exact hi
      | degree | clock | key | temp | value | acc => exact hf _ (by decide) (by decide)
    | row | prefixDegree | clock | output => exact hf _ (by decide) (by decide)
  rw [hu] at h₂
  have h₃ := ClosestValidityTools.clear_run (M := prog) (a := .temp) (self := .discard)
    (next := .skip) rfl U false
  have he : update U .temp [] = st row n m (unary r) tail [] out := by
    funext j
    cases j <;> rfl
  rw [he, show (U .temp).length = payload.length from List.length_reverse] at h₃
  exact (((h₁.trans h₂).le le_rfl).trans h₃).mono (by simp only [length_delimit]; omega)

private theorem skip_run (row : List Bool) (n m : ℕ) (xs : List Nat) (tail out : List Bool)
    (v : Bool) :
    RunLe prog (3 * (bitEncode xs).length + 1)
      ⟨some .skip, v, st row n m (unary xs.length) (bitEncode xs ++ tail) [] out⟩
      ⟨some .moveSuffix, false, st row n m [] tail [] out⟩ := by
  induction xs generalizing v with
  | nil => exact (Run.single rfl).le (by decide)
  | cons a xs ih =>
    have h₁ := skip_one row (bitEncode a) (bitEncode xs ++ tail) out n m xs.length v
    have he : bitEncode (a :: xs) ++ tail = delimit (bitEncode a) ++ (bitEncode xs ++ tail) :=
      List.append_assoc _ _ _
    rw [he]
    refine (h₁.trans (ih false)).mono ?_
    have hLen : (bitEncode (a :: xs)).length =
        (delimit (bitEncode a)).length + (bitEncode xs).length := List.length_append
    rw [hLen]
    omega

private theorem finish_run (row : List Bool) (n m : ℕ) (tail out : List Bool) :
    RunLe prog (2 * tail.length + 2 + (2 * row.length + 2))
      ⟨some .moveSuffix, false, st row n m [] tail [] out⟩
      ⟨some .done, false, st row n m [] [] [] (row ++ tail ++ out)⟩ := by
  let S := st row n m [] tail [] out
  obtain ⟨v, T, h₁, ha, ht, ho, hf⟩ := Host.move2_run (M := prog)
    (a := idOut) (t := .temp) (b := .output) (d := some) (gt := id) (dt := some) (g := id)
    (l₁ := .moveSuffix) (l₂ := .backSuffix) (l₃ := .copyRow) rfl rfl
    (by decide) (by decide) (by decide) (fun _ => rfl) tail tail [] false S
    (by simp [S, st, PermutationIdentityTable.boundary, PermutationIdentityTable.st]) rfl rfl rfl
  let U := st row n m [] [] [] (tail ++ out)
  have he : T = U := by
    funext j
    cases j with
    | temp => exact ht
    | output => simpa [S, U, st] using ho
    | identity j => cases j with
      | output => exact ha
      | degree | clock | key | temp | value | acc => exact hf _ (by decide) (by decide) (by decide)
    | row | prefixDegree | clock => exact hf _ (by decide) (by decide) (by decide)
  rw [he] at h₁
  have h₂ := ClosestValidityTools.copy_run (M := prog) (first := .copyRow)
    (second := .backRow) (next := .done) (a := .row) (b := .output) (t := .temp)
    rfl rfl (by decide) (by decide) (by decide) U v rfl
  have hEnd : update U .output (U .row ++ U .output) =
      st row n m [] [] [] (row ++ tail ++ out) := by
    funext j
    cases j <;> simp [U, st, List.append_assoc]
  rw [hEnd] at h₂
  exact (h₁.le le_rfl).trans h₂

/- Polynomial time for generating the ambient identity and making one scan and two transfers. -/
def time (n m inputBits : ℕ) : ℕ :=
  PermutationIdentityTable.time m + 2 * n + 3 * (m * (2 * m + 1)) + 2 * inputBits + 7

/- Actual fixed-point padding, preserving the source table, both unary degrees and the output
suffix. Only the extra fixed labels are emitted after the input table. -/
theorem run_append {n : ℕ} (q : Equiv.Perm (Fin n)) (k : ℕ) (out : List Bool) (v : Bool) :
    RunLe prog (time n (n + k) (table q).length)
      ⟨some (.identity .init), v, boundary q k out⟩
      ⟨some .done, false, boundary q k (table (padded q k) ++ out)⟩ := by
  let m := n + k
  let P := prefixValues n
  let T := bitEncode (suffixValues n k)
  have h₁ := init_run (table q) n m out v
  rw [identity_split] at h₁
  have h₂ := skip_run (table q) n m P T out false
  rw [show P.length = n from List.length_ofFn] at h₂
  have h₃ := finish_run (table q) n m T out
  have hz := PermutationSuccessorSeed.table_length_le (Equiv.refl (Fin (n + k)))
  rw [identity_split, List.length_append] at hz
  change (bitEncode P).length + T.length ≤ m * (2 * m + 1) at hz
  rw [table_padded]
  refine ((h₁.trans h₂).trans h₃).mono ?_
  change PermutationIdentityTable.time m + (2 * n + 2) + (3 * (bitEncode P).length + 1) +
    (2 * T.length + 2 + (2 * (table q).length + 2)) ≤
    PermutationIdentityTable.time m + 2 * n + 3 * (m * (2 * m + 1)) + 2 * (table q).length + 7
  omega

/- Fresh-output specialization. -/
theorem run {n : ℕ} (q : Equiv.Perm (Fin n)) (k : ℕ) (v : Bool) :
    RunLe prog (time n (n + k) (table q).length) ⟨some (.identity .init), v, boundary q k []⟩
      ⟨some .done, false, boundary q k (table (padded q k))⟩ := by
  simpa only [List.append_nil] using run_append q k [] v

/- A padding call can be embedded without altering caller stacks outside its workspace. -/
theorem run_embedded {J A : Type} [DecidableEq J] {Γ : J → Type}
    (E : SEmb (fun _ : K => Bool) Γ) (φ : Lab → A)
    {M : A → TM2.Stmt Γ A Bool} (hm : Embeds E φ prog M)
    {n : ℕ} (q : Equiv.Perm (Fin n)) (k : ℕ) (out : List Bool) (v : Bool)
    (S : ∀ j, List (Γ j)) (hs : Agree E (boundary q k out) S) :
    ∃ T, RunLe M (time n (n + k) (table q).length) ⟨some (φ (.identity .init)), v, S⟩
      ⟨some (φ .done), false, T⟩ ∧
      Agree E (boundary q k (table (padded q k) ++ out)) T ∧ Frame E S T :=
  runLe_embed φ hm (run_append q k out v) hs

end Cslib.Complexity.PermutationFixedPadding

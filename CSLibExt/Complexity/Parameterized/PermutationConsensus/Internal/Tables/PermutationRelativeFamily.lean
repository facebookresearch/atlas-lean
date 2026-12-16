/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.DepthFirst
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Tables.PermutationRelativeTable
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

/-! # Ordered relative-table scan of a nonempty canonical permutation family -/

namespace Cslib.Complexity.PermutationRelativeFamily

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PermutationConsensus.ClosestSearch (permWord relativeBlockTable)
open PermutationOrbitMinimum (table unary)

/- Canonical positive family encoding. The first row is the reference. -/
def familyBits {n : ℕ} (ps : List (Equiv.Perm (Fin n))) : List Bool :=
  bitEncode (ps.map permWord)

@[simp] theorem familyBits_nil (n : ℕ) : familyBits ([] : List (Equiv.Perm (Fin n))) = [] := rfl

@[simp] theorem familyBits_cons {n : ℕ} (p : Equiv.Perm (Fin n)) (ps : List (Equiv.Perm (Fin n))) :
    familyBits (p :: ps) = delimit (bitEncode (permWord p)) ++ familyBits ps := rfl

/- The requested relative permutation for a single target. -/
def relative {n : ℕ} (block : Bool) (p q : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  if block then relativeBlockTable p q else PermutationRelativeTable.swapTable p q

/- A concatenation of canonical table frames in target order, with no frame for the reference. -/
def resultBits {n : ℕ} (block : Bool) (p : Equiv.Perm (Fin n))
    (qs : List (Equiv.Perm (Fin n))) : List Bool :=
  DepthFirst.frames (qs.map fun q => table (relative block p q))

@[simp] theorem resultBits_nil {n : ℕ} (b : Bool) (p : Equiv.Perm (Fin n)) :
    resultBits b p [] = [] := rfl

@[simp] theorem resultBits_cons {n : ℕ} (b : Bool) (p q : Equiv.Perm (Fin n))
    (qs : List (Equiv.Perm (Fin n))) :
    resultBits b p (q :: qs) = delimit (table (relative b p q)) ++ resultBits b p qs := rfl

/- The frames are exactly the standard nested-list encoding of the target tables. -/
theorem resultBits_eq_encode {n : ℕ} (b : Bool) (p : Equiv.Perm (Fin n))
    (qs : List (Equiv.Perm (Fin n))) :
    resultBits b p qs = bitEncode (qs.map fun q => List.ofFn fun i => (relative b p q i).val) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [resultBits_cons, ih]
    rfl

def cap (m : ℕ) : ℕ := m * (2 * m + 1)

private theorem result_length {n : ℕ} (b : Bool) (p : Equiv.Perm (Fin n))
    (qs : List (Equiv.Perm (Fin n))) :
    (resultBits b p qs).length ≤ qs.length * (2 * cap (n + 1) + 1) := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    have h : (table (relative b p q)).length ≤ cap (n + 1) :=
      PermutationSuccessorSeed.table_length_le _
    simp only [resultBits_cons, List.length_append, length_delimit, List.length_cons,
      Nat.add_mul, Nat.one_mul]
    omega

/- Input, scan copy, framing scratch, output, and the two reusable subcomponents. -/
inductive K
  | source | scan | temp | acc | output | count (i : ListCount.K)
  | rel (i : PermutationRelativeTable.K)
  deriving DecidableEq, Fintype

/- Distinguish reading the initial reference and a subsequent target. -/
inductive Lab
  | copy | restore | split (reference : Bool) (l : PairSplit.Lab)
  | copyCount | restoreCount | count (l : ListCount.Lab) | bumpDegree | loop
  | rel (l : PermutationRelativeTable.Lab) | clearTarget | emit | clearReference
  | flush | done | bad
  deriving DecidableEq, Fintype

/- The preserved reference is shared directly with each relative-table call. -/
abbrev referenceStack : K := .rel (.wire .referenceRow)

/- The current raw target is passed directly to the one-target component. -/
abbrev targetStack : K := .rel (.wire .targetRow)

/- The returned table is consumed by the outer frame writer. -/
abbrev valueStack : K := .rel (.wire .output)

/- Unary anchored degree, available at the final boundary. -/
abbrev degreeStack : K := .count .count

def splitKeys (r : Bool) : ClosestValidityTools.SplitKeys K where
  src := .scan
  dst := if r then referenceStack else targetStack
  tmp := .temp
  sd := by cases r <;> decide
  st := by decide
  dt := by cases r <;> decide

def splitLabel (r : Bool) : PairSplit.Lab → Lab
  | .good => if r then .copyCount else .rel (.anchorCopy false)
  | .bad => .bad
  | l => .split r l

def countEmb : SEmb (fun _ : ListCount.K => Bool) (fun _ : K => Bool) :=
  ⟨.count, (fun _ _ => K.count.inj), fun _ => Equiv.refl Bool⟩

def countLabel : ListCount.Lab → Lab
  | .good => .bumpDegree
  | .bad => .bad
  | l => .count l

def relEmb : SEmb (fun _ : PermutationRelativeTable.K => Bool) (fun _ : K => Bool) :=
  ⟨.rel, (fun _ _ => K.rel.inj), fun _ => Equiv.refl Bool⟩

def relLabel : PermutationRelativeTable.Lab → Lab
  | .done => .clearTarget
  | .bad => .bad
  | l => .rel l

/- The source is copied once; only the scan copy is consumed. -/
def prog (b : Bool) : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .copy => moveB .source .temp some id .copy .restore
  | .restore => splitB .temp .source .scan some id id .restore (.split true .read)
  | .split r l => mapS (splitKeys r).emb (splitLabel r) (PairSplit.prog l)
  | .copyCount => moveB referenceStack .temp some id .copyCount .restoreCount
  | .restoreCount => splitB .temp referenceStack (.count .input) some id id
      .restoreCount (.count .loop)
  | .count l => mapS countEmb countLabel (ListCount.prog l)
  | .bumpDegree => .push degreeStack (fun _ => true) (.goto fun _ => .loop)
  | .loop => .peek .scan (fun _ o => o.isSome) <| .branch id
      (.goto fun _ => .split false .read) (.goto fun _ => .clearReference)
  | .rel l => mapS relEmb relLabel (PermutationRelativeTable.prog b l)
  | .clearTarget => cleanS [targetStack] .clearTarget .emit
  | .emit => emitFrame valueStack .acc some id .emit .loop
  | .clearReference => cleanS [referenceStack] .clearReference .flush
  | .flush => moveB .acc .output some id .flush .done
  | .done | .bad => .halt

private theorem embeds_split (b r : Bool) :
    Embeds (splitKeys r).emb (splitLabel r) PairSplit.prog (prog b) := by
  intro l
  cases l with
  | read | copy => exact .inl rfl
  | good | bad => exact .inr rfl

private theorem embeds_count (b : Bool) : Embeds countEmb countLabel ListCount.prog (prog b) := by
  intro l
  cases l with
  | good | bad => exact .inr rfl
  | loop | block | bump | clear => exact .inl rfl

private theorem embeds_rel (b : Bool) :
    Embeds relEmb relLabel (PermutationRelativeTable.prog b) (prog b) := by
  intro l
  cases l with
  | done | bad => exact .inr rfl
  | anchorCopy | anchorBack | anchorPush | copyCount | restoreCount | count | rot | inv | comp
    | clean => exact .inl rfl

structure W where
  source : List Bool := []
  scan : List Bool := []
  reference : List Bool := []
  target : List Bool := []
  value : List Bool := []
  degree : List Bool := []
  toCount : List Bool := []
  acc : List Bool := []
  output : List Bool := []

def st (w : W) : K → List Bool
  | .source => w.source
  | .scan => w.scan
  | .temp => []
  | .acc => w.acc
  | .output => w.output
  | .count k => ListCount.st w.toCount [] w.degree k
  | .rel k => PermutationRelativeTable.boundary w.reference w.target w.value k

/- Boundary stacks: source, unary degree, and result (possibly above a caller suffix). -/
def boundary (source degree out : List Bool) : K → List Bool :=
  st { source := source, degree := degree, output := out }

private theorem relative_wire (r t o : List Bool) (k : PermutationRelativeTable.Wire) :
    PermutationRelativeTable.boundary r t o (.wire k) =
      (match k with
      | .referenceRow => r
      | .targetRow => t
      | .output => o
      | _ => []) := by
  cases k <;> rfl

private theorem copy_run (b : Bool) (x out : List Bool) (v : Bool) :
    RunLe (prog b) (2 * x.length + 2) ⟨some .copy, v, boundary x [] out⟩
      ⟨some (.split true .read), false, st { source := x, scan := x, output := out }⟩ := by
  let S := boundary x [] out
  have hr := ClosestValidityTools.copy_run (M := prog b) (a := .source) (b := .scan)
    (t := .temp) (first := .copy) (second := .restore) (next := .split true .read)
    rfl rfl (by decide) (by decide) (by decide) S v rfl
  have he : update S .scan (S .source ++ S .scan) =
      st { source := x, scan := x, output := out } := by
    funext k
    cases k <;> simp [S, boundary, st]
  rwa [he] at hr

def readPut (r : Bool) (w : W) (p tail : List Bool) : W :=
  if r then { w with reference := p, scan := tail } else { w with target := p, scan := tail }

private theorem split_run (b r : Bool) (w : W) (p tail : List Bool) (v : Bool)
    (ha : w.scan = delimit p ++ tail) (hb : (if r then w.reference else w.target) = []) :
    ∃ u, RunLe (prog b) (2 * p.length + 2) ⟨some (.split r .read), v, st w⟩
      ⟨some (splitLabel r .good), u, st (readPut r w p tail)⟩ := by
  obtain ⟨u, hr⟩ := ClosestValidityTools.split_run (splitKeys r) (splitLabel r)
    (embeds_split b r) p tail (st w) v ha rfl
  have he : update (update (st w) (splitKeys r).src tail) (splitKeys r).dst
      (p ++ st w (splitKeys r).dst) = st (readPut r w p tail) := by
    funext k
    cases r <;> cases k with
    | rel j => cases j with
      | wire j => cases j <;> simp_all [st, readPut, splitKeys, relative_wire]
      | count j => cases j <;> rfl
      | temp | rot | inv | comp => rfl
    | source | scan | temp | acc | output | count => simp [st, readPut, splitKeys]
  rw [he] at hr
  exact ⟨u, hr⟩

private theorem count_run {n : ℕ} (p : Equiv.Perm (Fin n)) (b : Bool) (w : W) (v : Bool)
    (hp : w.reference = bitEncode (permWord p)) (hd : w.degree = []) (hc : w.toCount = []) :
    RunLe (prog b) (6 * (bitEncode (permWord p)).length + 4)
      ⟨some .copyCount, v, st w⟩ ⟨some .loop, false, st { w with degree := unary (n + 1) }⟩ := by
  let T := st { w with toCount := w.reference }
  let U := st { w with degree := unary n }
  have h₁ := ClosestValidityTools.copy_run (M := prog b) (a := referenceStack) (b := .count .input)
    (t := .temp) (first := .copyCount) (second := .restoreCount) (next := .count .loop)
    rfl rfl (by decide) (by decide) (by decide) (st w) v rfl
  have he : update (st w) (.count .input) (st w referenceStack ++ st w (.count .input)) = T := by
    funext k
    cases k with
    | count j => cases j <;> simp [T, st, relative_wire, ListCount.st, hc]
    | source | scan | temp | acc | output | rel => rfl
  rw [he, show (st w referenceStack).length = (bitEncode (permWord p)).length from
    congrArg List.length hp] at h₁
  have h₂ := ListCount.run_some (bitDecode_bitEncode (permWord p)) [] false
  rw [show (permWord p).length = n from List.length_ofFn, List.append_nil] at h₂
  have hT : Agree countEmb (ListCount.st (bitEncode (permWord p)) [] []) T := by
    intro k
    cases k <;> simp [countEmb, T, st, hd, hp, ListCount.st]
  have hU : Agree countEmb (ListCount.st [] [] (unary n)) U := by
    intro k
    cases k <;> simp [countEmb, U, st, hc, ListCount.st]
  have hf : Frame countEmb T U := by
    intro k hk
    cases k with
    | count j => exact False.elim (hk j rfl)
    | source | scan | temp | acc | output | rel => rfl
  have h₃ : Run (prog b) 1 ⟨some .bumpDegree, false, U⟩
      ⟨some .loop, false, st { w with degree := unary (n + 1) }⟩ := by
    apply Run.single
    have he' : TM2.stepAux ((prog b) .bumpDegree) false U =
        ⟨some .loop, false, update U degreeStack (true :: unary n)⟩ := rfl
    rw [he']
    congr 1
    funext k
    cases k with
    | count j => cases j <;> rfl
    | source | scan | temp | acc | output | rel => rfl
  exact ((h₁.trans (ClosestValidityTools.embed_to (embeds_count b) h₂ hT hU hf)).trans
    (h₃.le le_rfl)).mono (by omega)

def live (x rest ref deg acc out : List Bool) : W :=
  { source := x, scan := rest, reference := ref, degree := deg, acc := acc, output := out }

private theorem prep_run {n : ℕ} (p : Equiv.Perm (Fin n)) (qs : List (Equiv.Perm (Fin n)))
    (b : Bool) (out : List Bool) (v : Bool) :
    RunLe (prog b) (2 * (familyBits (p :: qs)).length + 8 * (bitEncode (permWord p)).length + 8)
      ⟨some .copy, v, boundary (familyBits (p :: qs)) [] out⟩
      ⟨some .loop, false,
        st (live (familyBits (p :: qs)) (familyBits qs) (bitEncode (permWord p))
          (unary (n + 1)) [] out)⟩ := by
  let x := familyBits (p :: qs)
  let r := bitEncode (permWord p)
  let W₁ : W := { source := x, scan := x, output := out }
  let W₂ := readPut true W₁ r (familyBits qs)
  have h₁ := copy_run b x out v
  obtain ⟨u, h₂⟩ := split_run b true W₁ r (familyBits qs) false rfl rfl
  have h₃ := count_run p b W₂ u rfl rfl rfl
  exact ((h₁.trans h₂).trans h₃).mono (by change 2 * x.length + 2 + (2 * r.length + 2) +
    (6 * r.length + 4) ≤ 2 * x.length + 8 * r.length + 8; omega)

private theorem rel_run {n : ℕ} (p q : Equiv.Perm (Fin n)) (b : Bool) (w : W) (v : Bool)
    (hp : w.reference = bitEncode (permWord p)) (hq : w.target = bitEncode (permWord q)) :
    let lp := (bitEncode (permWord p)).length
    let lq := (bitEncode (permWord q)).length
    RunLe (prog b) (if b then PermutationRelativeTable.blockTime (n + 1) lp lq else
        PermutationRelativeTable.swapTime (n + 1) lp lq)
      ⟨some (.rel (.anchorCopy false)), v, st w⟩
      ⟨some .clearTarget, false, st { w with value := table (relative b p q) ++ w.value }⟩ := by
  have hr := PermutationRelativeTable.run p q b w.value v
  have hS : Agree relEmb (PermutationRelativeTable.boundary (bitEncode (permWord p))
      (bitEncode (permWord q)) w.value) (st w) := by
    intro k
    change PermutationRelativeTable.boundary w.reference w.target w.value k = _
    rw [hp, hq]
    exact (List.map_id _).symm
  have hT : Agree relEmb (PermutationRelativeTable.boundary (bitEncode (permWord p))
      (bitEncode (permWord q)) (table (relative b p q) ++ w.value))
      (st { w with value := table (relative b p q) ++ w.value }) := by
    intro k
    change PermutationRelativeTable.boundary w.reference w.target
      (table (relative b p q) ++ w.value) k = _
    rw [hp, hq]
    exact (List.map_id _).symm
  have hf : Frame relEmb (st w) (st { w with value := table (relative b p q) ++ w.value }) := by
    intro k hk
    cases k with
    | rel j => exact False.elim (hk j rfl)
    | source | scan | temp | acc | output | count => rfl
  exact ClosestValidityTools.embed_to (embeds_rel b) hr hS hT hf

def emitted (w : W) : W :=
  { w with target := [], value := [], acc := (delimit w.value).reverse ++ w.acc }

private theorem emit_run (b : Bool) (w : W) :
    RunLe (prog b) (w.target.length + w.value.length + 2) ⟨some .clearTarget, false, st w⟩
      ⟨some .loop, false, st (emitted w)⟩ := by
  let S := st { w with target := [] }
  have h₁ := ClosestValidityTools.clear_run (M := prog b) (a := targetStack) (self := .clearTarget)
    (next := .emit) rfl (st w) false
  have he : update (st w) targetStack [] = S := by
    funext k
    cases k with
    | rel j => cases j with
      | wire z => cases z <;> rfl
      | count z => cases z <;> rfl
      | temp | rot | inv | comp => rfl
    | source | scan | temp | acc | output | count => rfl
  rw [he] at h₁
  obtain ⟨T, h₂, hv, ha, hf⟩ := emitFrame_run (M := prog b) (a := valueStack) (b := .acc)
    (d := some) (g := id) (self := .emit) (next := .loop) rfl (by decide) id (fun _ => rfl)
    w.value [] false S rfl (by simp [S, st, relative_wire])
  have hEnd : T = st (emitted w) := by
    unfold emitted
    funext k
    cases k with
    | acc => simpa [S, st] using ha
    | rel j => cases j with
      | wire z => cases z <;> first | exact hv | exact hf _ (by simp) (by simp)
      | count z => cases z <;> exact hf _ (by simp) (by simp)
      | temp | rot | inv | comp => exact hf _ (by simp) (by simp)
    | source | scan | temp | output | count => exact hf _ (by simp) (by simp)
  rw [hEnd] at h₂
  refine (h₁.trans (h₂.le le_rfl)).mono ?_
  change w.target.length + 1 + (w.value.length + 1) ≤ _
  omega

/- The reusable one-target bound at the given raw row lengths. -/
def targetTime (b : Bool) (m lp lq : ℕ) : ℕ :=
  if b then PermutationRelativeTable.blockTime m lp lq
  else PermutationRelativeTable.swapTime m lp lq

private theorem target_mono (b : Bool) (m lp lq L : ℕ) (hp : lp ≤ L) (hq : lq ≤ L) :
    targetTime b m lp lq ≤ targetTime b m L L := by
  let B := cap m
  cases b
  · change 2 * lp + 3 + (2 * lq + 3) + (6 * B + 3) + PermutationTableInverse.time m B +
      PermutationTableCompose.time m B B + (B + 1) ≤
      2 * L + 3 + (2 * L + 3) + (6 * B + 3) + PermutationTableInverse.time m B +
        PermutationTableCompose.time m B B + (B + 1)
    omega
  · change 2 * lp + 3 + (2 * lq + 3) + (6 * B + 3) + PermutationTableInverse.time m B +
      PermutationSuccessorSeed.Rotation.time m + 2 * PermutationTableInverse.time m B +
      4 * PermutationTableCompose.time m B B + (B + 1) ≤
      2 * L + 3 + (2 * L + 3) + (6 * B + 3) + PermutationTableInverse.time m B +
        PermutationSuccessorSeed.Rotation.time m + 2 * PermutationTableInverse.time m B +
        4 * PermutationTableCompose.time m B B + (B + 1)
    omega

def visitTime (b : Bool) (m L : ℕ) : ℕ := targetTime b m L L + 3 * L + cap m + 5

private theorem visit_run {n : ℕ} (p q : Equiv.Perm (Fin n)) (b : Bool) (L : ℕ)
    (x rest acc out : List Bool) (v : Bool)
    (hp : (bitEncode (permWord p)).length ≤ L) (hq : (bitEncode (permWord q)).length ≤ L) :
    RunLe (prog b) (visitTime b (n + 1) L)
      ⟨some .loop, v,
        st (live x (delimit (bitEncode (permWord q)) ++ rest)
          (bitEncode (permWord p)) (unary (n + 1)) acc out)⟩
      ⟨some .loop, false,
        st (live x rest (bitEncode (permWord p)) (unary (n + 1))
          ((delimit (table (relative b p q))).reverse ++ acc) out)⟩ := by
  let a := bitEncode (permWord p)
  let c := bitEncode (permWord q)
  let z := table (relative b p q)
  let S := live x (delimit c ++ rest) a (unary (n + 1)) acc out
  let T := readPut false S c rest
  have h₀ : Run (prog b) 1 ⟨some .loop, v, st S⟩ ⟨some (.split false .read), true, st S⟩ := by
    apply Run.single
    unfold S
    cases c <;> rfl
  obtain ⟨u, h₁⟩ := split_run b false S c rest true rfl rfl
  have h₂ := rel_run p q b T u rfl rfl
  have h₃ := emit_run b { T with value := z }
  have hv : table (relative b p q) ++ T.value = z := List.append_nil _
  rw [hv] at h₂
  have hb := target_mono b (n + 1) a.length c.length L hp hq
  have hc : c.length ≤ L := hq
  have hz : z.length ≤ cap (n + 1) := PermutationSuccessorSeed.table_length_le _
  refine (((h₀.le le_rfl).trans h₁).trans h₂ |>.trans h₃).mono ?_
  change 1 + (2 * c.length + 2) + targetTime b (n + 1) a.length c.length +
    (c.length + z.length + 2) ≤ targetTime b (n + 1) L L + 3 * L + cap (n + 1) + 5
  omega

private theorem finish_run (b : Bool) (x ref deg acc out : List Bool) (v : Bool) :
    ∃ u, RunLe (prog b) (ref.length + acc.length + 3)
      ⟨some .loop, v, st (live x [] ref deg acc out)⟩
      ⟨some .done, u, boundary x deg (acc.reverse ++ out)⟩ := by
  let S := st (live x [] ref deg acc out)
  let T := st (live x [] [] deg acc out)
  have h₀ : Run (prog b) 1 ⟨some .loop, v, S⟩ ⟨some .clearReference, false, S⟩ := Run.single rfl
  have h₁ := ClosestValidityTools.clear_run (M := prog b) (a := referenceStack)
    (self := .clearReference) (next := .flush) rfl S false
  have he : update S referenceStack [] = T := by
    funext k
    cases k with
    | rel j => cases j with
      | wire z => cases z <;> rfl
      | count z => cases z <;> rfl
      | temp | rot | inv | comp => rfl
    | source | scan | temp | acc | output | count => rfl
  rw [he] at h₁
  obtain ⟨u, h₂⟩ := ClosestValidityTools.move_run (M := prog b) (a := .acc) (b := .output)
    (self := .flush) (next := .done) rfl (by decide) T false
  have hEnd : update (update T .acc []) .output ((T .acc).reverse ++ T .output) =
      boundary x deg (acc.reverse ++ out) := by
    funext k
    cases k <;> simp [T, boundary, st, live]
  rw [hEnd] at h₂
  exact ⟨u, (((h₀.le le_rfl).trans h₁).trans h₂).mono (by
    change 1 + (ref.length + 1) + (acc.length + 1) ≤ _
    omega)⟩

private theorem scan_run {n : ℕ} (p : Equiv.Perm (Fin n)) (b : Bool) (L : ℕ)
    (x : List Bool) (hp : (bitEncode (permWord p)).length ≤ L) :
    ∀ (qs : List (Equiv.Perm (Fin n))) (acc out : List Bool) (v : Bool),
      (familyBits qs).length ≤ L →
      ∃ u, RunLe (prog b) (qs.length * visitTime b (n + 1) L + (resultBits b p qs).length +
          acc.length + (bitEncode (permWord p)).length + 3)
        ⟨some .loop, v, st (live x (familyBits qs) (bitEncode (permWord p))
          (unary (n + 1)) acc out)⟩
        ⟨some .done, u, boundary x (unary (n + 1)) (acc.reverse ++ resultBits b p qs ++ out)⟩ := by
  intro qs
  induction qs with
  | nil =>
    intro acc out v _
    obtain ⟨u, hr⟩ := finish_run b x (bitEncode (permWord p)) (unary (n + 1)) acc out v
    refine ⟨u, ?_⟩
    simp only [familyBits_nil, resultBits_nil, List.length_nil, Nat.zero_mul, Nat.zero_add,
      Nat.add_zero, List.append_nil]
    exact hr.mono (by omega)
  | cons q qs ih =>
    intro acc out v hRow
    have hq : (bitEncode (permWord q)).length ≤ L := by
      simp only [familyBits_cons, List.length_append, length_delimit] at hRow
      omega
    have hRest : (familyBits qs).length ≤ L := by
      simp only [familyBits_cons, List.length_append] at hRow
      omega
    let frame := delimit (table (relative b p q))
    have h₁ := visit_run p q b L x (familyBits qs) acc out v hp hq
    obtain ⟨u, h₂⟩ := ih (frame.reverse ++ acc) out false hRest
    have hOut : (frame.reverse ++ acc).reverse ++ resultBits b p qs ++ out =
        acc.reverse ++ resultBits b p (q :: qs) ++ out := by
      simp [frame, List.append_assoc]
    rw [hOut] at h₂
    refine ⟨u, (h₁.trans h₂).mono ?_⟩
    simp only [List.length_cons, resultBits_cons, List.length_append, List.length_reverse,
      Nat.add_mul, Nat.one_mul, frame]
    omega

/- An upper bound in anchored degree, total input bits, and number of targets. -/
def time (b : Bool) (m L targets : ℕ) : ℕ :=
  11 * L + 11 + targets * (targetTime b m L L + 3 * L + 3 * cap m + 6)

/- Canonical family scan: skip its first row, emit each relative table in order, preserve the
source and output suffix, and leave only the unary anchored degree besides them. -/
theorem run_append {n : ℕ} (p : Equiv.Perm (Fin n)) (qs : List (Equiv.Perm (Fin n)))
    (b : Bool) (out : List Bool) (v : Bool) :
    let x := familyBits (p :: qs)
    ∃ u, RunLe (prog b) (time b (n + 1) x.length qs.length) ⟨some .copy, v, boundary x [] out⟩
      ⟨some .done, u, boundary x (unary (n + 1)) (resultBits b p qs ++ out)⟩ := by
  let x := familyBits (p :: qs)
  let ref := bitEncode (permWord p)
  have h₁ := prep_run p qs b out v
  have hp : ref.length ≤ x.length := by
    simp only [x, familyBits_cons, List.length_append, length_delimit]
    change ref.length ≤ 2 * ref.length + 1 + _
    omega
  have hq : (familyBits qs).length ≤ x.length := by simp [x]
  obtain ⟨u, h₂⟩ := scan_run p b x.length x hp qs [] out false hq
  simp only [List.length_nil, List.reverse_nil, List.nil_append, Nat.add_zero] at h₂
  have hz := result_length b p qs
  refine ⟨u, (h₁.trans h₂).mono ?_⟩
  change 2 * x.length + 8 * ref.length + 8 +
    (qs.length * visitTime b (n + 1) x.length + (resultBits b p qs).length + ref.length + 3) ≤
    11 * x.length + 11 + qs.length *
      (targetTime b (n + 1) x.length x.length + 3 * x.length + 3 * cap (n + 1) + 6)
  simp only [visitTime]
  have he : targetTime b (n + 1) x.length x.length + 3 * x.length + 3 * cap (n + 1) + 6 =
      (targetTime b (n + 1) x.length x.length + 3 * x.length + cap (n + 1) + 5) +
        (2 * cap (n + 1) + 1) := by omega
  rw [he]
  simp only [Nat.mul_add] at hz ⊢
  omega

/- The degree and number of rows in a canonical nonempty family are bounded by its bit length. -/
theorem input_bounds {n : ℕ} (p : Equiv.Perm (Fin n)) (qs : List (Equiv.Perm (Fin n))) :
    n ≤ (familyBits (p :: qs)).length ∧ qs.length + 1 ≤ (familyBits (p :: qs)).length := by
  have hp := decoded_list_length_le (bitDecode_bitEncode (permWord p))
  rw [show (permWord p).length = n from List.length_ofFn] at hp
  have hq := decoded_list_length_le (bitDecode_bitEncode ((p :: qs).map permWord))
  have hr : (bitEncode (permWord p)).length ≤ (familyBits (p :: qs)).length := by
    simp only [familyBits_cons, List.length_append, length_delimit]
    omega
  exact ⟨hp.trans hr, by simpa only [familyBits, List.length_map, List.length_cons] using hq⟩

/- Standard fresh-output family scan. -/
theorem run {n : ℕ} (p : Equiv.Perm (Fin n)) (qs : List (Equiv.Perm (Fin n)))
    (b : Bool) (v : Bool) :
    let x := familyBits (p :: qs)
    ∃ u, RunLe (prog b) (time b (n + 1) x.length qs.length) ⟨some .copy, v, boundary x [] []⟩
      ⟨some .done, u, boundary x (unary (n + 1)) (resultBits b p qs)⟩ := by
  simpa only [List.append_nil] using run_append p qs b [] v

/- A bound using only input bit length and anchored degree. -/
theorem run_lengthBound {n : ℕ} (p : Equiv.Perm (Fin n))
    (qs : List (Equiv.Perm (Fin n))) (b : Bool) (v : Bool) :
    let x := familyBits (p :: qs)
    ∃ u, RunLe (prog b) (time b (n + 1) x.length x.length) ⟨some .copy, v, boundary x [] []⟩
      ⟨some .done, u, boundary x (unary (n + 1)) (resultBits b p qs)⟩ := by
  obtain ⟨u, hr⟩ := run p qs b v
  have h := Nat.le_of_succ_le (input_bounds p qs).2
  refine ⟨u, hr.mono ?_⟩
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

/- A caller can reuse the family scanner without altering stacks outside its workspace. -/
theorem run_embedded {J A : Type} [DecidableEq J] {Γ : J → Type}
    (E : SEmb (fun _ : K => Bool) Γ) (φ : Lab → A)
    {M : A → TM2.Stmt Γ A Bool} {b : Bool} (hm : Embeds E φ (prog b) M)
    {n : ℕ} (p : Equiv.Perm (Fin n)) (qs : List (Equiv.Perm (Fin n)))
    (out : List Bool) (v : Bool) (S : ∀ j, List (Γ j))
    (hS : Agree E (boundary (familyBits (p :: qs)) [] out) S) :
    let x := familyBits (p :: qs)
    ∃ u T, RunLe M (time b (n + 1) x.length qs.length) ⟨some (φ .copy), v, S⟩
      ⟨some (φ .done), u, T⟩ ∧
      Agree E (boundary x (unary (n + 1)) (resultBits b p qs ++ out)) T ∧ Frame E S T := by
  obtain ⟨u, hr⟩ := run_append p qs b out v
  obtain ⟨T, ht, ha, hf⟩ := runLe_embed φ hm hr hS
  exact ⟨u, T, ht, ha, hf⟩

end Cslib.Complexity.PermutationRelativeFamily

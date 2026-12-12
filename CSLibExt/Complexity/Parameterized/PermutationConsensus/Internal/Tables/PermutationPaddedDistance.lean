/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Tables.PermutationFixedPadding
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Tables.PermutationRelativeDistance
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

/-! # Padded relative-distance test on canonical permutation tables -/

namespace Cslib.Complexity.PermutationPaddedDistance

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open PermutationOrbitMinimum (table unary)
open PermutationFixedPadding (padded)

/- Canonical raw image sequence, in index order. -/
def values {n : ℕ} (a : Equiv.Perm (Fin n)) : List Nat := List.ofFn fun i => (a i).val

/- The encoded image sequence is the standard table encoding. -/
theorem encode_values {n : ℕ} (a : Equiv.Perm (Fin n)) : bitEncode (values a) = table a := rfl

/- Exact verdict for a common ambient degree after padding the target's suffix. -/
noncomputable def accepts {n : ℕ} (k : ℕ) (a : Equiv.Perm (Fin (n + k)))
    (q : Equiv.Perm (Fin n)) (rad : ℕ) : Bool :=
  decide (PermutationRelativeDistance.distance a (padded q k) ≤ rad)

/- Four preserved parameters and one intermediate padded table. -/
inductive Wire | candidate | tested | radius | realSize | ambientSize | extended
  deriving DecidableEq

instance : Fintype Wire := Fintype.ofList
  [.candidate, .tested, .radius, .realSize, .ambientSize, .extended]
  (by intro j; cases j <;> decide)

/- The counting, padding and distance workspaces share named input and output wires. -/
inductive K | wire (k : Wire) | temp | count (target : Bool) (k : ListCount.K)
  | pad (k : PermutationFixedPadding.K) | dist (k : PermutationRelativeDistance.K)
  deriving DecidableEq, Fintype

/- Enter at `.measure false` to derive sizes, or at `.pad (.identity .init)` with sizes. -/
inductive Lab | measure (target : Bool) | restore (target : Bool)
  | count (target : Bool) (l : ListCount.Lab) | pad (l : PermutationFixedPadding.Lab)
  | dist (l : PermutationRelativeDistance.Lab) | clean (answer : Bool) | done (answer : Bool) | bad
  deriving DecidableEq, Fintype

def base {A : Type} (e : A → K) (h : Injective e) :
    SEmb (fun _ : A => Bool) (fun _ : K => Bool) := ⟨e, h, fun _ => Equiv.refl Bool⟩

def rekey {A : Type} [DecidableEq A]
    (E : SEmb (fun _ : A => Bool) (fun _ : K => Bool)) (a : A) (k : Wire)
    (fresh : ∀ j, E.e j ≠ .wire k) : SEmb (fun _ : A => Bool) (fun _ : K => Bool) where
  e j := if j = a then .wire k else E.e j
  inj x y h := by
    by_cases hx : x = a <;> by_cases hy : y = a
    · exact hx.trans hy.symm
    · have he : K.wire k = E.e y := by simpa [hx, hy] using h
      exact (fresh y he.symm).elim
    · have he : E.e x = K.wire k := by simpa [hx, hy] using h
      exact (fresh x he).elim
    · exact E.inj (by simpa [hx, hy] using h)
  ι _ := Equiv.refl Bool

theorem apart {A : Type} [DecidableEq A]
    {E : SEmb (fun _ : A => Bool) (fun _ : K => Bool)} {a : A} {k j : Wire}
    {h : ∀ t, E.e t ≠ .wire k} (other : ∀ t, E.e t ≠ .wire j) (hne : k ≠ j) :
    ∀ t, (rekey E a k h).e t ≠ .wire j := by
  intro t
  by_cases ht : t = a <;> simp [rekey, ht, other, hne]

def rowWire (b : Bool) : Wire := if b then .tested else .candidate
def sizeWire (b : Bool) : Wire := if b then .realSize else .ambientSize

def countEmb (b : Bool) : SEmb (fun _ : ListCount.K => Bool) (fun _ : K => Bool) :=
  rekey (base (K.count b) (fun _ _ h => (K.count.inj h).2)) .count (sizeWire b)
    (by intro; simp [base])

def padEmb : SEmb (fun _ : PermutationFixedPadding.K => Bool) (fun _ : K => Bool) :=
  let e := base K.pad (fun _ _ => K.pad.inj)
  let a := rekey e .row .tested (by intro; simp [e, base])
  let b := rekey a .prefixDegree .realSize (apart (by intro; simp [e, base]) (by decide))
  let c := rekey b (.identity .degree) .ambientSize
    (apart (apart (by intro; simp [e, base]) (by decide)) (by decide))
  rekey c .output .extended
    (apart (apart (apart (by intro; simp [e, base]) (by decide)) (by decide)) (by decide))

def distEmb : SEmb (fun _ : PermutationRelativeDistance.K => Bool) (fun _ : K => Bool) :=
  let e := base K.dist (fun _ _ => K.dist.inj)
  let a := rekey e (.wire .left) .candidate (by intro; simp [e, base])
  let b := rekey a (.wire .right) .extended (apart (by intro; simp [e, base]) (by decide))
  let c := rekey b (.wire .degree) .ambientSize
    (apart (apart (by intro; simp [e, base]) (by decide)) (by decide))
  rekey c (.wire .radius) .radius
    (apart (apart (apart (by intro; simp [e, base]) (by decide)) (by decide)) (by decide))

def afterCount (b : Bool) : Lab := if b then .pad (.identity .init) else .measure true

def countLabel (b : Bool) : ListCount.Lab → Lab
  | .good => afterCount b
  | .bad => .bad
  | l => .count b l

def padLabel : PermutationFixedPadding.Lab → Lab
  | .done => .dist (.inv .init)
  | .bad => .bad
  | l => .pad l

def distLabel : PermutationRelativeDistance.Lab → Lab
  | .done b => .clean b
  | .bad => .bad
  | l => .dist l

def cleanKeys (dropSizes : Bool) : List K :=
  if dropSizes then [.wire .extended, .wire .realSize, .wire .ambientSize] else [.wire .extended]

/- Actual padded test. The counted version discards its computed unary sizes at return. -/
def prog (dropSizes : Bool) : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .measure b => moveB (.wire (rowWire b)) .temp some id (.measure b) (.restore b)
  | .restore b => splitB .temp (.wire (rowWire b)) (.count b .input) some id id
      (.restore b) (.count b .loop)
  | .count b l => mapS (countEmb b) (countLabel b) (ListCount.prog l)
  | .pad l => mapS padEmb padLabel (PermutationFixedPadding.prog l)
  | .dist l => mapS distEmb distLabel (PermutationRelativeDistance.prog l)
  | .clean b => cleanS (cleanKeys dropSizes) (.clean b) (.done b)
  | .done _ | .bad => .halt

private theorem embeds_count (drop b : Bool) :
    Embeds (countEmb b) (countLabel b) ListCount.prog (prog drop) := by
  intro l
  cases l with
  | good | bad => exact .inr rfl
  | loop | block | bump | clear => exact .inl rfl

private theorem embeds_pad (drop : Bool) :
    Embeds padEmb padLabel PermutationFixedPadding.prog (prog drop) := by
  intro l
  cases l with
  | done | bad => exact .inr rfl
  | identity | copyClock | backClock | skip | block | discard | moveSuffix | backSuffix
    | copyRow | backRow => exact .inl rfl

private theorem embeds_dist (drop : Bool) :
    Embeds distEmb distLabel PermutationRelativeDistance.prog (prog drop) := by
  intro l
  cases l with
  | done | bad => exact .inr rfl
  | inv | comp | count | copyRadius | restoreRadius | compare | inspect | clean => exact .inl rfl

abbrev Bank := Wire → List Bool
abbrev Buffers := Bool → List Bool

def st (w : Bank) (buf : Buffers := fun _ => []) : K → List Bool
  | .wire k => w k
  | .count b .input => buf b
  | _ => []

def input (a q r n m : List Bool) : Bank
  | .candidate => a
  | .tested => q
  | .radius => r
  | .realSize => n
  | .ambientSize => m
  | .extended => []

/- Boundary of the counted call; only two canonical tables and the unary radius are live. -/
def boundary (a q : List Bool) (r : ℕ) : K → List Bool := st (input a q (unary r) [] [])

/- Boundary of the pre-sized call, preserving unary real and ambient sizes. -/
def sizedBoundary (a q : List Bool) (r n m : ℕ) : K → List Bool :=
  st (input a q (unary r) (unary n) (unary m))

private theorem st_put (w : Bank) (j : Wire) (x : List Bool) :
    st (update w j x) = update (st w) (.wire j) x := by
  funext k
  cases k with
  | wire k => by_cases h : k = j <;> simp [st, h, update_of_ne]
  | count b k => cases k <;> rfl
  | temp | pad | dist => rfl

private theorem count_run {d : ℕ} (q : Equiv.Perm (Fin d)) (w : Bank) (drop b v : Bool)
    (hq : w (rowWire b) = table q) (hd : w (sizeWire b) = []) :
    RunLe (prog drop) (6 * (table q).length + 3) ⟨some (.measure b), v, st w⟩
      ⟨some (afterCount b), false, st (update w (sizeWire b) (unary d))⟩ := by
  let T := st w (fun j => if j = b then table q else [])
  let U := st (update w (sizeWire b) (unary d))
  have h₁ := ClosestValidityTools.copy_run (M := prog drop) (a := .wire (rowWire b))
    (b := .count b .input) (t := .temp) (first := .measure b) (second := .restore b)
    (next := .count b .loop) rfl rfl (by simp) (by simp) (by simp) (st w) v rfl
  have he : update (st w) (.count b .input)
      (st w (fun _ => []) (.wire (rowWire b)) ++ st w (fun _ => []) (.count b .input)) = T := by
    funext j
    cases j with
    | count s k => cases k <;> by_cases h : s = b <;> simp [T, st, hq, h]
    | wire | temp | pad | dist => rfl
  rw [he, show (st w (fun _ => []) (.wire (rowWire b))).length = (table q).length from
    congrArg List.length hq] at h₁
  have h₂ := ListCount.run_some (bitDecode_bitEncode (values q)) [] false
  rw [encode_values, show (values q).length = d from List.length_ofFn, List.append_nil] at h₂
  have ht : Agree (countEmb b) (ListCount.st (table q) [] []) T := by
    intro j
    cases j <;> simp [countEmb, rekey, base, T, st, hd, ListCount.st]
  have hu : Agree (countEmb b) (ListCount.st [] [] (unary d)) U := by
    intro j
    cases j <;> simp [countEmb, rekey, base, U, st, ListCount.st]
  have hf : Frame (countEmb b) T U := by
    intro j hj
    cases j with
    | wire k =>
      by_cases h : k = sizeWire b
      · subst k; exact False.elim (hj .count rfl)
      · simp [T, U, st, h]
    | count s k => cases k with
      | input =>
        by_cases h : s = b
        · subst s; exact False.elim (hj .input rfl)
        · simp [T, U, st, h]
      | scratch | count => rfl
    | temp | pad | dist => rfl
  exact (h₁.trans (ClosestValidityTools.embed_to (embeds_count drop b) h₂ ht hu hf)).mono (by omega)

private theorem pad_agree {n : ℕ} (q : Equiv.Perm (Fin n)) (k : ℕ) (w : Bank)
    (hq : w .tested = table q) (hn : w .realSize = unary n) (hm : w .ambientSize = unary (n + k)) :
    Agree padEmb (PermutationFixedPadding.boundary q k (w .extended)) (st w) := by
  intro j
  cases j with
  | row | prefixDegree | clock | temp | output =>
    simp [padEmb, rekey, base, st, hq, hn, PermutationFixedPadding.boundary,
      PermutationFixedPadding.st]
  | identity j => cases j <;> simp [padEmb, rekey, base, st, hm,
      PermutationFixedPadding.boundary, PermutationFixedPadding.st,
      PermutationIdentityTable.boundary, PermutationIdentityTable.st]

private theorem pad_run {n : ℕ} (q : Equiv.Perm (Fin n)) (k : ℕ) (w : Bank) (drop v : Bool)
    (hq : w .tested = table q) (hn : w .realSize = unary n) (hm : w .ambientSize = unary (n + k)) :
    RunLe (prog drop) (PermutationFixedPadding.time n (n + k) (table q).length)
      ⟨some (.pad (.identity .init)), v, st w⟩
      ⟨some (.dist (.inv .init)), false,
        st (update w .extended (table (padded q k) ++ w .extended))⟩ := by
  let T := update w .extended (table (padded q k) ++ w .extended)
  have ht : Agree padEmb (PermutationFixedPadding.boundary q k (table (padded q k) ++ w .extended))
      (st T) := by
    have h := pad_agree q k T (by simp [T, hq]) (by simp [T, hn]) (by simp [T, hm])
    simpa [T] using h
  have hf : Frame padEmb (st w) (st T) := by
    rw [st_put]
    exact Frame.update (E := padEmb) (st w) .output _
  exact ClosestValidityTools.embed_to (embeds_pad drop) (PermutationFixedPadding.run_append q k _ v)
    (pad_agree q k w hq hn hm) ht hf

private theorem dist_wire {m : ℕ} (a q : Equiv.Perm (Fin m)) (r : ℕ)
    (k : PermutationRelativeDistance.Wire) :
    PermutationRelativeDistance.boundary a q r (.wire k) =
      (match k with
      | .left => table a
      | .right => table q
      | .degree => unary m
      | .radius => unary r
      | _ => []) := by cases k <;> rfl

private theorem dist_run {m : ℕ} (a q : Equiv.Perm (Fin m)) (r : ℕ) (w : Bank) (drop : Bool)
    (ha : w .candidate = table a) (hq : w .extended = table q)
    (hr : w .radius = unary r) (hm : w .ambientSize = unary m) :
    RunLe (prog drop) (PermutationRelativeDistance.time m (table a).length (table q).length r)
      ⟨some (.dist (.inv .init)), false, st w⟩
      ⟨some (.clean (decide (PermutationRelativeDistance.distance a q ≤ r))), false, st w⟩ := by
  have h : Agree distEmb (PermutationRelativeDistance.boundary a q r) (st w) := by
    intro j
    cases j with
    | wire k => cases k <;> simp [distEmb, rekey, base, st, dist_wire, ha, hq, hr, hm]
    | temp | inv | comp | count => rfl
  exact PermutationRelativeDistance.run_embedded (embeds_dist drop) a q r false (st w) h

private theorem cleanup_run (w : Bank) (drop ok : Bool) (B : ℕ)
    (he : (w .extended).length ≤ B) (hn : (w .realSize).length ≤ B)
    (hm : (w .ambientSize).length ≤ B) :
    RunLe (prog drop) (B + 1) ⟨some (.clean ok), false, st w⟩
      ⟨some (.done ok), false, st (input (w .candidate) (w .tested) (w .radius)
        (if drop then [] else w .realSize) (if drop then [] else w .ambientSize))⟩ := by
  have hr := clean_run (M := prog drop) (self := .clean ok) (next := .done ok)
    rfl (by cases drop <;> decide) B false (st w) (by
      intro j hj
      cases drop <;> cases j with
      | wire k => cases k <;> simp_all [cleanKeys, st]
      | temp | count | pad | dist => simp_all [cleanKeys])
  have hf : (fun j => if j ∈ cleanKeys drop then [] else (st w) j) =
      st (input (w .candidate) (w .tested) (w .radius)
        (if drop then [] else w .realSize) (if drop then [] else w .ambientSize)) := by
    funext j
    cases drop <;> cases j with
    | wire k => cases k <;> simp [cleanKeys, st, input]
    | count b k => cases k <;> rfl
    | temp | pad | dist => rfl
  rwa [hf] at hr

/- Polynomial bound for the pre-sized call. -/
def sizedTime (n m leftBits rightBits rad : ℕ) : ℕ :=
  let B := m * (2 * m + 1)
  PermutationFixedPadding.time n m rightBits +
    PermutationRelativeDistance.time m leftBits B rad + (B + 1)

/- Polynomial bound for counting both encoded rows, then running the padded comparison. -/
def time (n m leftBits rightBits rad : ℕ) : ℕ :=
  6 * leftBits + 6 * rightBits + 6 + sizedTime n m leftBits rightBits rad

private theorem core_run {n : ℕ} (k : ℕ) (a : Equiv.Perm (Fin (n + k)))
    (q : Equiv.Perm (Fin n)) (r : ℕ) (drop v : Bool) :
    RunLe (prog drop) (sizedTime n (n + k) (table a).length (table q).length r)
      ⟨some (.pad (.identity .init)), v, sizedBoundary (table a) (table q) r n (n + k)⟩
      ⟨some (.done (accepts k a q r)), false,
        if drop then boundary (table a) (table q) r else
          sizedBoundary (table a) (table q) r n (n + k)⟩ := by
  let m := n + k
  let B := m * (2 * m + 1)
  let S := input (table a) (table q) (unary r) (unary n) (unary m)
  let T := update S .extended (table (padded q k))
  have h₁ := pad_run q k S drop v rfl rfl rfl
  simp only [show S .extended = [] from rfl, List.append_nil] at h₁
  have h₂ := dist_run a (padded q k) r T drop rfl rfl rfl rfl
  have hB : (table (padded q k)).length ≤ B := PermutationSuccessorSeed.table_length_le _
  have hm : m ≤ B := Nat.le_mul_of_pos_right _ (by omega)
  have hn : n ≤ B := (Nat.le_add_right n k).trans hm
  have h₃ := cleanup_run T drop (accepts k a q r) B hB
    (by simpa only [T, update_of_ne (by decide : Wire.realSize ≠ .extended), S, input,
      List.length_replicate] using hn)
    (by simpa only [T, update_of_ne (by decide : Wire.ambientSize ≠ .extended), S, input,
      List.length_replicate] using hm)
  have hCost : PermutationRelativeDistance.time m (table a).length (table (padded q k)).length r ≤
      PermutationRelativeDistance.time m (table a).length B r := by
    have hLen : (table (padded q k)).length ≤ m * (2 * m + 1) := hB
    simp only [PermutationRelativeDistance.time, PermutationTableCompose.time]
    omega
  have h := ((h₁.trans h₂).trans h₃).mono
    (Nat.add_le_add_right (Nat.add_le_add_left hCost
      (PermutationFixedPadding.time n m (table q).length)) (B + 1))
  cases drop <;> exact h

/- The pre-sized call preserves both tables, both sizes, and the unary radius. -/
theorem run_sized {n : ℕ} (k : ℕ) (a : Equiv.Perm (Fin (n + k)))
    (q : Equiv.Perm (Fin n)) (r : ℕ) (v : Bool) :
    RunLe (prog false) (sizedTime n (n + k) (table a).length (table q).length r)
      ⟨some (.pad (.identity .init)), v, sizedBoundary (table a) (table q) r n (n + k)⟩
      ⟨some (.done (accepts k a q r)), false, sizedBoundary (table a) (table q) r n (n + k)⟩ :=
  core_run k a q r false v

/- Count both degrees from the canonical encoded tables and restore the three-stack layout. -/
theorem run {n : ℕ} (k : ℕ) (a : Equiv.Perm (Fin (n + k)))
    (q : Equiv.Perm (Fin n)) (r : ℕ) (v : Bool) :
    RunLe (prog true) (time n (n + k) (table a).length (table q).length r)
      ⟨some (.measure false), v, boundary (table a) (table q) r⟩
      ⟨some (.done (accepts k a q r)), false, boundary (table a) (table q) r⟩ := by
  let S := input (table a) (table q) (unary r) [] []
  let T := update S .ambientSize (unary (n + k))
  have h₁ := count_run a S true false v rfl rfl
  have h₂ := count_run q T true true false rfl rfl
  have h₃ := core_run k a q r true false
  have he : st (update T .realSize (unary n)) = sizedBoundary (table a) (table q) r n (n + k) := by
    funext j
    cases j with
    | wire k => cases k <;> rfl
    | count b k => cases k <;> rfl
    | temp | pad | dist => rfl
  change RunLe (prog true) (6 * (table q).length + 3) _
    ⟨some (.pad (.identity .init)), false, st (update T .realSize (unary n))⟩ at h₂
  rw [he] at h₂
  exact ((h₁.trans h₂).trans h₃).mono (by unfold time; omega)

/- Embedded counted comparison restores the complete caller layout. -/
theorem run_embedded {J L : Type} [DecidableEq J]
    {E : SEmb (fun _ : K => Bool) (fun _ : J => Bool)} {φ : Lab → L}
    {M : L → TM2.Stmt (fun _ : J => Bool) L Bool} (he : Embeds E φ (prog true) M)
    {n : ℕ} (k : ℕ) (a : Equiv.Perm (Fin (n + k))) (q : Equiv.Perm (Fin n)) (r : ℕ)
    (v : Bool) (S : J → List Bool) (hS : Agree E (boundary (table a) (table q) r) S) :
    RunLe M (time n (n + k) (table a).length (table q).length r)
      ⟨some (φ (.measure false)), v, S⟩ ⟨some (φ (.done (accepts k a q r))), false, S⟩ :=
  ClosestValidityTools.embed_to he (run k a q r v) hS hS (fun _ _ => rfl)

end Cslib.Complexity.PermutationPaddedDistance

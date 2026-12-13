/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Tables.PermutationSuccessorSeed
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Tables.PermutationTableInverse
public import CSLibExt.Computability.Complexity.PolynomialEncoding.ListCount
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

/-! # An actual successor-table machine on a canonical positive row -/

namespace Cslib.Complexity.PermutationSuccessorTable

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PermutationConsensus.ClosestSearch (permWord)
open PermutationOrbitMinimum (table unary)
open PermutationSuccessorSeed

/- Cyclic successor in the anchored word, as a conjugate of finite rotation. -/
def successor {n : ℕ} (p : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  anchor p * finRotate (n + 1) * (anchor p)⁻¹

/- In word order, this conjugate sends each label to its next cyclic label. -/
theorem successor_anchor {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin (n + 1)) :
    successor p (anchor p i) = anchor p (finRotate (n + 1) i) := by
  simp [successor, Equiv.Perm.mul_apply]

/- Shared wires plus distinct private stacks for all subcomponents. -/
inductive K
  | source | output | temp | degree | anchored | rotation | inverse | product
  | count (k : ListCount.K) | rot (k : Rotation.K) | inv (k : PermutationTableInverse.K)
  | comp (second : Bool) (k : PermutationTableCompose.K)
  deriving DecidableEq, Fintype

/- Two prep passes, four subcalls, and final cleanup. -/
inductive Lab
  | copyAnchor | restoreAnchor | addZero | copyCount | restoreCount | count (l : ListCount.Lab)
  | rot (l : Rotation.Lab) | inv (l : PermutationTableInverse.Lab)
  | comp (second : Bool) (l : PermutationTableCompose.Lab) | cleanup | done | bad
  deriving DecidableEq, Fintype

def baseEmb {A : Type} (e : A → K) (h : Injective e) :
    SEmb (fun _ : A => Bool) (fun _ : K => Bool) := ⟨e, h, fun _ => Equiv.refl Bool⟩

def rekey {A : Type} [DecidableEq A]
    (E : SEmb (fun _ : A => Bool) (fun _ : K => Bool)) (a : A) (k : K)
    (fresh : ∀ j, E.e j ≠ k) : SEmb (fun _ : A => Bool) (fun _ : K => Bool) where
  e j := if j = a then k else E.e j
  inj x y h := by
    by_cases hx : x = a <;> by_cases hy : y = a
    · exact hx.trans hy.symm
    · have e : k = E.e y := by simpa [hx, hy] using h
      exact (fresh y e.symm).elim
    · have e : E.e x = k := by simpa [hx, hy] using h
      exact (fresh x e).elim
    · exact E.inj (by simpa [hx, hy] using h)
  ι _ := Equiv.refl Bool

theorem apart {A : Type} [DecidableEq A]
    {E : SEmb (fun _ : A => Bool) (fun _ : K => Bool)} {a : A} {k t : K}
    {h : ∀ j, E.e j ≠ k} (hE : ∀ j, E.e j ≠ t) (hkt : k ≠ t) :
    ∀ j, (rekey E a k h).e j ≠ t := by
  intro j
  by_cases hj : j = a <;> simp [rekey, hj, hE, hkt]

def countEmb : SEmb (fun _ : ListCount.K => Bool) (fun _ : K => Bool) :=
  rekey (baseEmb .count (fun _ _ => K.count.inj)) .count .degree (by intro; simp [baseEmb])

def rotEmb : SEmb (fun _ : Rotation.K => Bool) (fun _ : K => Bool) :=
  let e := baseEmb K.rot (fun _ _ => K.rot.inj)
  let a := rekey e Rotation.degree .degree (by intro; simp [e, baseEmb])
  rekey a .output .rotation (apart (by intro; simp [e, baseEmb]) (by decide))

def invEmb : SEmb (fun _ : PermutationTableInverse.K => Bool) (fun _ : K => Bool) :=
  let e := baseEmb K.inv (fun _ _ => K.inv.inj)
  let a := rekey e .degree .degree (by intro; simp [e, baseEmb])
  let b := rekey a PermutationTableInverse.source .anchored
    (apart (by intro; simp [e, baseEmb]) (by decide))
  rekey b .output .inverse
    (apart (apart (by intro; simp [e, baseEmb]) (by decide)) (by decide))

def compEmb (second : Bool) :
    SEmb (fun _ : PermutationTableCompose.K => Bool) (fun _ : K => Bool) :=
  let e := baseEmb (K.comp second) (fun _ _ h => (K.comp.inj h).2)
  let a := rekey e .degree .degree (by intro; simp [e, baseEmb])
  let b := rekey a PermutationTableCompose.left (if second then .product else .anchored)
    (apart (by cases second <;> intro <;> simp [e, baseEmb]) (by cases second <;> decide))
  let c := rekey b .right (if second then .inverse else .rotation)
    (apart (apart (by cases second <;> intro <;> simp [e, baseEmb])
      (by cases second <;> decide)) (by cases second <;> decide))
  rekey c .output (if second then .output else .product)
    (apart (apart (apart (by cases second <;> intro <;> simp [e, baseEmb])
      (by cases second <;> decide)) (by cases second <;> decide)) (by cases second <;> decide))

def countLabel : ListCount.Lab → Lab
  | .good => .rot (.identity .init)
  | .bad => .bad
  | l => .count l

def rotLabel : Rotation.Lab → Lab
  | .done => .inv .init
  | l => .rot l

def invLabel : PermutationTableInverse.Lab → Lab
  | .done => .comp false .copy
  | .bad => .bad
  | l => .inv l

def compLabel (second : Bool) : PermutationTableCompose.Lab → Lab
  | .done => if second then .cleanup else .comp true .copy
  | .bad => .bad
  | l => .comp second l

def cleanKeys : List K := [.degree, .anchored, .rotation, .inverse, .product]

/- Concrete Bool-stack computation from just the encoded positive row. -/
def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .copyAnchor => moveB .source .temp some id .copyAnchor .restoreAnchor
  | .restoreAnchor => splitB .temp .source .anchored some id id .restoreAnchor .addZero
  | .addZero => .push .anchored (fun _ => false) (.goto fun _ => .copyCount)
  | .copyCount => moveB .anchored .temp some id .copyCount .restoreCount
  | .restoreCount => splitB .temp .anchored (.count .input) some id id .restoreCount (.count .loop)
  | .count l => mapS countEmb countLabel (ListCount.prog l)
  | .rot l => mapS rotEmb rotLabel (Rotation.prog l)
  | .inv l => mapS invEmb invLabel (PermutationTableInverse.prog l)
  | .comp b l => mapS (compEmb b) (compLabel b) (PermutationTableCompose.prog l)
  | .cleanup => cleanS cleanKeys .cleanup .done
  | .done | .bad => .halt

private theorem embeds_count : Embeds countEmb countLabel ListCount.prog prog := by
  intro l
  cases l with
  | good | bad => exact .inr rfl
  | loop | block | bump | clear => exact .inl rfl

private theorem embeds_rot : Embeds rotEmb rotLabel Rotation.prog prog := by
  intro l
  cases l with
  | done => exact .inr rfl
  | identity | seed | reverse | restore => exact .inl rfl

private theorem embeds_inv : Embeds invEmb invLabel PermutationTableInverse.prog prog := by
  intro l
  cases l with
  | done | bad => exact .inr rfl
  | init | restore | loop | find | emit | inc | incBack | clearKey | flush => exact .inl rfl

private theorem embeds_comp (b : Bool) :
    Embeds (compEmb b) (compLabel b) PermutationTableCompose.prog prog := by
  intro l
  cases l with
  | done | bad => exact .inr rfl
  | copy | restore | loop | split | fuel | fuelBack | cursor | clearKey | lookup | emit | flush =>
    exact .inl rfl

structure W where
  source : List Bool := []
  output : List Bool := []
  anchored : List Bool := []
  degree : List Bool := []
  rotation : List Bool := []
  inverse : List Bool := []
  product : List Bool := []
  toCount : List Bool := []

def st (w : W) : K → List Bool
  | .source => w.source
  | .output => w.output
  | .anchored => w.anchored
  | .degree => w.degree
  | .rotation => w.rotation
  | .inverse => w.inverse
  | .product => w.product
  | .count .input => w.toCount
  | _ => []

/- Boundary: the preserved positive row, optional output suffix, and empty private stacks. -/
def boundary (row out : List Bool) : K → List Bool := st { source := row, output := out }

private theorem seed_run {n : ℕ} (p : Equiv.Perm (Fin n)) (out : List Bool) (v : Bool) :
    RunLe prog (2 * (bitEncode (permWord p)).length + 3)
      ⟨some .copyAnchor, v, boundary (bitEncode (permWord p)) out⟩
      ⟨some .copyCount, false,
        st { source := bitEncode (permWord p), output := out, anchored := table (anchor p) }⟩ := by
  have hr := PermutationSuccessorSeed.anchor_run (M := prog) (a := .source) (b := .anchored)
    (t := .temp) (first := .copyAnchor) (second := .restoreAnchor) (push := .addZero)
    (next := .copyCount) rfl rfl rfl (by decide) (by decide) (by decide)
    p (boundary (bitEncode (permWord p)) out) v rfl rfl rfl
  have he : update (boundary (bitEncode (permWord p)) out) .anchored (table (anchor p)) =
      st { source := bitEncode (permWord p), output := out, anchored := table (anchor p) } := by
    funext k
    cases k <;> try rfl
    rename_i j
    cases j <;> rfl
  rwa [he] at hr

private theorem count_run {m : ℕ} (p : Equiv.Perm (Fin m)) (w : W)
    (hp : w.anchored = table p) (hc : w.toCount = []) (hd : w.degree = []) :
    RunLe prog (6 * (table p).length + 3) ⟨some .copyCount, false, st w⟩
      ⟨some (.rot (.identity .init)), false, st { w with degree := unary m }⟩ := by
  let T := st { w with toCount := table p }
  let U := st { w with degree := unary m }
  have h₁ := ClosestValidityTools.copy_run (M := prog) (a := .anchored) (b := .count .input)
    (t := .temp) (first := .copyCount) (second := .restoreCount) (next := .count .loop)
    rfl rfl (by decide) (by decide) (by decide) (st w) false rfl
  have he : update (st w) (.count .input) (st w .anchored ++ st w (.count .input)) = T := by
    funext k
    cases k with
    | count j => cases j <;> simp [T, st, hc, hp]
    | source | output | temp | degree | anchored | rotation | inverse | product | rot | inv
      | comp => rfl
  rw [he, show (st w .anchored).length = (table p).length from congrArg List.length hp] at h₁
  have hDecode : bitDecode (table p) = some (List.ofFn fun i => (p i).val) := bitDecode_bitEncode _
  have h₂ := ListCount.run_some hDecode [] false
  rw [List.length_ofFn, List.append_nil] at h₂
  have hT : Agree countEmb (ListCount.st (table p) [] []) T := by
    intro k
    cases k <;> simp [countEmb, baseEmb, rekey, T, st, hd, ListCount.st]
  have hU : Agree countEmb (ListCount.st [] [] (unary m)) U := by
    intro k
    cases k <;> simp [countEmb, baseEmb, rekey, U, st, hc, ListCount.st]
  have hf : Frame countEmb T U := by
    intro k hk
    cases k with
    | degree => exact False.elim (hk .count rfl)
    | count j => cases j with
      | input => exact False.elim (hk .input rfl)
      | scratch | count => rfl
    | source | output | temp | anchored | rotation | inverse | product | rot | inv | comp => rfl
  exact (h₁.trans (ClosestValidityTools.embed_to embeds_count h₂ hT hU hf)).mono (by omega)

private theorem rot_run (n : ℕ) (w : W) (hd : w.degree = unary (n + 1)) (v : Bool) :
    ∃ u, RunLe prog (Rotation.time (n + 1)) ⟨some (.rot (.identity .init)), v, st w⟩
      ⟨some (.inv .init), u,
        st { w with rotation := table (finRotate (n + 1)) ++ w.rotation }⟩ := by
  obtain ⟨u, hr⟩ := Rotation.run_append n w.rotation v
  refine ⟨u, ClosestValidityTools.embed_to embeds_rot hr ?_ ?_ ?_⟩
  · intro k
    cases k with
    | temp | output => simp [rotEmb, rekey, baseEmb, st, Rotation.boundary, Rotation.st]
    | identity j => cases j <;> simp [rotEmb, rekey, baseEmb, st, hd, Rotation.boundary,
        Rotation.st, PermutationIdentityTable.boundary, PermutationIdentityTable.st]
  · intro k
    cases k with
    | temp | output => simp [rotEmb, rekey, baseEmb, st, Rotation.boundary, Rotation.st]
    | identity j => cases j <;> simp [rotEmb, rekey, baseEmb, st, hd, Rotation.boundary,
        Rotation.st, PermutationIdentityTable.boundary, PermutationIdentityTable.st]
  · intro k hk
    cases k <;> try rfl
    · exact False.elim (hk .output rfl)
    · rename_i j; cases j <;> rfl

private theorem inv_run {m : ℕ} (p : Equiv.Perm (Fin m)) (w : W)
    (hd : w.degree = unary m) (hp : w.anchored = table p) (v : Bool) :
    ∃ u, RunLe prog (PermutationTableInverse.time m (table p).length)
      ⟨some (.inv .init), v, st w⟩
      ⟨some (.comp false .copy), u, st { w with inverse := table p⁻¹ ++ w.inverse }⟩ := by
  obtain ⟨u, hr⟩ := PermutationTableInverse.run_append p w.inverse v
  refine ⟨u, ClosestValidityTools.embed_to embeds_inv hr ?_ ?_ ?_⟩
  · intro k
    cases k with
    | degree | clock | temp | accumulator | output =>
      simp [invEmb, rekey, baseEmb, st, hd, PermutationTableInverse.boundary,
        PermutationTableInverse.st]
    | find j =>
      have h (t : DensestKSubgraph.Internal.KeepOrder.K) :
          DensestKSubgraph.Internal.KeepOrder.st [] [] [] [] t = [] := by
        cases t with
        | temp => rfl
        | word s | work s => cases s <;> rfl
      cases j <;> simp [invEmb, rekey, baseEmb, st, hp, PermutationTableInverse.boundary,
        PermutationTableInverse.st, PermutationTableInverse.FindPosition.st, h]
  · intro k
    cases k with
    | degree | clock | temp | accumulator | output =>
      simp [invEmb, rekey, baseEmb, st, hd, PermutationTableInverse.boundary,
        PermutationTableInverse.st]
    | find j =>
      have h (t : DensestKSubgraph.Internal.KeepOrder.K) :
          DensestKSubgraph.Internal.KeepOrder.st [] [] [] [] t = [] := by
        cases t with
        | temp => rfl
        | word s | work s => cases s <;> rfl
      cases j <;> simp [invEmb, rekey, baseEmb, st, hp, PermutationTableInverse.boundary,
        PermutationTableInverse.st, PermutationTableInverse.FindPosition.st, h]
  · intro k hk
    cases k <;> try rfl
    · exact False.elim (hk .output rfl)
    · rename_i j; cases j <;> rfl

def dest (b : Bool) (w : W) : List Bool := if b then w.output else w.product

def put (b : Bool) (w : W) (x : List Bool) : W :=
  if b then { w with output := x } else { w with product := x }

private theorem comp_agree {m : ℕ} (p q : Equiv.Perm (Fin m)) (b : Bool) (w : W)
    (hd : w.degree = unary m)
    (hp : (if b then w.product else w.anchored) = table p)
    (hq : (if b then w.inverse else w.rotation) = table q) :
    Agree (compEmb b) (PermutationTableCompose.boundary p q (dest b w)) (st w) := by
  intro k
  cases b <;> cases k
  case false.lookup j => cases j <;> simp_all [compEmb, rekey, baseEmb, st,
    PermutationTableCompose.boundary, PermutationTableCompose.st, IndexedLookup.st]
  case true.lookup j => cases j <;> simp_all [compEmb, rekey, baseEmb, st,
    PermutationTableCompose.boundary, PermutationTableCompose.st, IndexedLookup.st]
  all_goals simp_all [compEmb, rekey, baseEmb, st, dest,
    PermutationTableCompose.boundary, PermutationTableCompose.st]

private theorem comp_run {m : ℕ} (p q : Equiv.Perm (Fin m)) (b : Bool) (w : W)
    (hd : w.degree = unary m)
    (hp : (if b then w.product else w.anchored) = table p)
    (hq : (if b then w.inverse else w.rotation) = table q) (v : Bool) :
    ∃ u, RunLe prog (PermutationTableCompose.time m (table p).length (table q).length)
      ⟨some (.comp b .copy), v, st w⟩
      ⟨some (if b then .cleanup else .comp true .copy), u,
        st (put b w (table (p * q) ++ dest b w))⟩ := by
  obtain ⟨u, hr⟩ := PermutationTableCompose.run_append p q (dest b w) v
  let T := put b w (table (p * q) ++ dest b w)
  have hT : Agree (compEmb b) (PermutationTableCompose.boundary p q (table (p * q) ++ dest b w))
      (st T) := by
    have ht : dest b T = table (p * q) ++ dest b w := by cases b <;> rfl
    rw [← ht]
    exact comp_agree p q b T (by cases b <;> exact hd)
      (by cases b <;> assumption) (by cases b <;> assumption)
  have hf : Frame (compEmb b) (st w) (st T) := by
    intro k hk
    cases b <;> cases k <;> try rfl
    all_goals first | exact False.elim (hk .output rfl) | (rename_i j; cases j <;> rfl)
  exact ⟨u, ClosestValidityTools.embed_to (embeds_comp b) hr (comp_agree p q b w hd hp hq) hT hf⟩

private theorem cleanup_run (w : W) (B : ℕ) (v : Bool)
    (hd : w.degree.length ≤ B) (ha : w.anchored.length ≤ B) (hr : w.rotation.length ≤ B)
    (hi : w.inverse.length ≤ B) (hp : w.product.length ≤ B) (hc : w.toCount = []) :
    RunLe prog (B + 1) ⟨some .cleanup, v, st w⟩
      ⟨some .done, false, boundary w.source w.output⟩ := by
  have h := clean_run (M := prog) (self := .cleanup) (next := .done)
    rfl (by decide) B v (st w) (by intro k hk; cases k <;> simp_all [cleanKeys, st])
  have he : (fun k => if k ∈ cleanKeys then [] else st w k) = boundary w.source w.output := by
    funext k
    cases k with
    | count j => cases j <;> simp [cleanKeys, st, boundary, hc]
    | source | output | temp | degree | anchored | rotation | inverse | product | rot | inv
      | comp => simp [cleanKeys, st, boundary]
  rwa [he] at h

/- Uniform polynomial bound using a size cap for all intermediate degree-`m` tables. -/
def time (m inputBits : ℕ) : ℕ :=
  let B := m * (2 * m + 1)
  2 * inputBits + 3 + (6 * B + 3) + Rotation.time m + PermutationTableInverse.time m B +
    2 * PermutationTableCompose.time m B B + (B + 1)

/- Build the complete cyclic successor table from the positive row alone. The source and
output suffix are preserved, and all private stacks are empty on return. -/
theorem run_append {n : ℕ} (p : Equiv.Perm (Fin n)) (out : List Bool) (v : Bool) :
    RunLe prog (time (n + 1) (bitEncode (permWord p)).length)
      ⟨some .copyAnchor, v, boundary (bitEncode (permWord p)) out⟩
      ⟨some .done, false, boundary (bitEncode (permWord p)) (table (successor p) ++ out)⟩ := by
  let a := anchor p
  let r := finRotate (n + 1)
  let m := n + 1
  let B := m * (2 * m + 1)
  let w₁ : W := { source := bitEncode (permWord p), output := out, anchored := table a }
  let w₂ : W := { w₁ with degree := unary m }
  let w₃ : W := { w₂ with rotation := table r }
  let w₄ : W := { w₃ with inverse := table a⁻¹ }
  let w₅ : W := { w₄ with product := table (a * r) }
  let w₆ : W := { w₅ with output := table (successor p) ++ out }
  have h₁ := seed_run p out v
  have h₂ := count_run a w₁ rfl rfl rfl
  obtain ⟨v₃, h₃⟩ := rot_run n w₂ rfl false
  have he₃ : { w₂ with rotation := table r ++ w₂.rotation } = w₃ := by simp [w₂, w₁, w₃]
  rw [he₃] at h₃
  obtain ⟨v₄, h₄⟩ := inv_run a w₃ rfl rfl v₃
  have he₄ : { w₃ with inverse := table a⁻¹ ++ w₃.inverse } = w₄ := by simp [w₃, w₂, w₁, w₄]
  rw [he₄] at h₄
  obtain ⟨v₅, h₅⟩ := comp_run a r false w₄ rfl rfl rfl v₄
  have he₅ : put false w₄ (table (a * r) ++ dest false w₄) = w₅ := by
    simp [put, dest, w₄, w₃, w₂, w₁, w₅]
  rw [he₅] at h₅
  obtain ⟨v₆, h₆⟩ := comp_run (a * r) a⁻¹ true w₅ rfl rfl rfl v₅
  have he₆ : put true w₅ (table (a * r * a⁻¹) ++ dest true w₅) = w₆ := rfl
  rw [he₆] at h₆
  have hA : (table a).length ≤ B := table_length_le a
  have hR : (table r).length ≤ B := table_length_le r
  have hI : (table a⁻¹).length ≤ B := table_length_le a⁻¹
  have hP : (table (a * r)).length ≤ B := table_length_le (a * r)
  have hD : (unary m).length ≤ B := by
    rw [List.length_replicate]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have h₇ := cleanup_run w₆ B v₆ hD hA hR hI hP rfl
  have invBound : PermutationTableInverse.time m (table a).length ≤
      PermutationTableInverse.time m B := by
    unfold PermutationTableInverse.time PermutationTableInverse.roundTime
      PermutationTableInverse.FindPosition.time
    gcongr
  have compBound (x y : ℕ) (hx : x ≤ B) (hy : y ≤ B) :
      PermutationTableCompose.time m x y ≤ PermutationTableCompose.time m B B := by
    unfold PermutationTableCompose.time PermutationTableCompose.roundTime
    gcongr
  have h5B := compBound _ _ hA hR
  have h6B := compBound _ _ hP hI
  have hr := ((((((h₁.trans h₂).trans h₃).trans h₄).trans h₅).trans h₆).trans h₇)
  refine hr.mono ?_
  change 2 * (bitEncode (permWord p)).length + 3 + (6 * (table a).length + 3) +
      Rotation.time m + PermutationTableInverse.time m (table a).length +
      PermutationTableCompose.time m (table a).length (table r).length +
      PermutationTableCompose.time m (table (a * r)).length (table a⁻¹).length + (B + 1) ≤
    2 * (bitEncode (permWord p)).length + 3 + (6 * B + 3) + Rotation.time m +
      PermutationTableInverse.time m B + 2 * PermutationTableCompose.time m B B + (B + 1)
  omega

/- Successor table with initially empty output. -/
theorem run {n : ℕ} (p : Equiv.Perm (Fin n)) (v : Bool) :
    RunLe prog (time (n + 1) (bitEncode (permWord p)).length)
      ⟨some .copyAnchor, v, boundary (bitEncode (permWord p)) []⟩
      ⟨some .done, false, boundary (bitEncode (permWord p)) (table (successor p))⟩ := by
  simpa only [List.append_nil] using run_append p [] v

/- The last label in word order points back to the anchor zero. -/
theorem successor_wrap {n : ℕ} (p : Equiv.Perm (Fin n)) :
    successor p (anchor p (Fin.last n)) = 0 := by
  rw [successor_anchor, finRotate_last]
  simp [anchor, Equiv.permCongr_apply, Equiv.optionCongr_apply]

/- A larger program can resume at the renamed return label, with all other stacks intact. -/
theorem run_embedded {J A : Type} [DecidableEq J] {Γ : J → Type}
    (E : SEmb (fun _ : K => Bool) Γ) (φ : Lab → A)
    {M : A → TM2.Stmt Γ A Bool} (hm : Embeds E φ prog M)
    {n : ℕ} (p : Equiv.Perm (Fin n)) (out : List Bool) (v : Bool)
    (S : ∀ j, List (Γ j)) (hS : Agree E (boundary (bitEncode (permWord p)) out) S) :
    ∃ T, RunLe M (time (n + 1) (bitEncode (permWord p)).length) ⟨some (φ .copyAnchor), v, S⟩
      ⟨some (φ .done), false, T⟩ ∧
      Agree E (boundary (bitEncode (permWord p)) (table (successor p) ++ out)) T ∧ Frame E S T :=
  runLe_embed φ hm (run_append p out v) hS

end Cslib.Complexity.PermutationSuccessorTable

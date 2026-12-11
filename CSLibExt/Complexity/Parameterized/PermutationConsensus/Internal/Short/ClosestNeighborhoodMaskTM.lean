/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Short.ClosestNeighborhoodMask
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestValidityTools
public import Mathlib.Tactic.DeriveFintype

/-! # Closest Neighborhood Mask TM -/

@[expose] public section

namespace Cslib.Complexity.ClosestNeighborhoodMask

open Turing Function MetaMathlibExt.TM2Program ClosestValidityTools PolynomialEncoding
open Cslib.Complexity.PermutationConsensus.ClosestSearch.ShortLocalTrace (neighborhood)

set_option autoImplicit false

/- The source mask and unary radius are retained. `fuel`, `scan`, `rev` and `temp` are scratch. -/
inductive K | source | radius | fuel | scan | rev | output | temp
  deriving DecidableEq

instance : Fintype K := Fintype.ofList [.source, .radius, .fuel, .scan, .rev, .output, .temp]
  (by intro k; cases k <;> decide)

/- A scan carries the preceding bit; an emit label additionally carries the current bit. -/
inductive Lab | copyMask | backMask | copyRadius | backRadius | loop
  | scanBit (prev : Bool) | emit (prev cur : Bool) | rebuild | finalRev | finalOut | done
  deriving DecidableEq, Fintype

/- Duplicate the inputs, repeatedly widen the working mask, then emit it in original order. -/
def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .copyMask => moveB .source .temp some id .copyMask .backMask
  | .backMask => splitB .temp .source .scan some id id .backMask .copyRadius
  | .copyRadius => moveB .radius .temp some id .copyRadius .backRadius
  | .backRadius => splitB .temp .radius .fuel some id id .backRadius .loop
  | .loop => .peek .fuel (fun _ b => b.isSome) <| .branch id
      (.pop .fuel (fun _ _ => false) <| .goto fun _ => .scanBit false)
      (.goto fun _ => .finalRev)
  | .scanBit p => .peek .scan (fun _ b => b.isSome) <| .branch id
      (.pop .scan (fun _ b => b.getD false) <| .goto fun a => .emit p a)
      (.goto fun _ => .rebuild)
  | .emit p a => .peek .scan (fun _ b => p || a || b.getD false) <|
      .push .rev id <| .goto fun _ => .scanBit a
  | .rebuild => moveB .rev .scan some id .rebuild .loop
  | .finalRev => moveB .scan .rev some id .finalRev .finalOut
  | .finalOut => moveB .rev .output some id .finalOut .done
  | .done => .halt

/- Explicit call and loop layout. The undo buffer is empty at each phase boundary. -/
def st (src : List Bool) (radius fuel : ℕ) (scan rev out : List Bool) : K → List Bool
  | .source => src
  | .radius => List.replicate radius true
  | .fuel => List.replicate fuel true
  | .scan => scan
  | .rev => rev
  | .output => out
  | .temp => []

/- Only the input mask, unary radius, and optional output suffix are populated. -/
abbrev initial (src : List Bool) (t : ℕ) (out : List Bool) : K → List Bool := st src t 0 [] [] out

variable (src : List Bool) (t u : ℕ) (r a o q : List Bool)

@[simp] private lemma st_source : st src t u r a o .source = src := rfl
@[simp] private lemma st_radius : st src t u r a o .radius = List.replicate t true := rfl
@[simp] private lemma st_fuel : st src t u r a o .fuel = List.replicate u true := rfl
@[simp] private lemma st_scan : st src t u r a o .scan = r := rfl
@[simp] private lemma st_rev : st src t u r a o .rev = a := rfl
@[simp] private lemma st_output : st src t u r a o .output = o := rfl

@[simp] private lemma set_scan : update (st src t u r a o) .scan q = st src t u q a o := by
  funext k
  cases k <;> rfl

@[simp] private lemma set_rev : update (st src t u r a o) .rev q = st src t u r q o := by
  funext k
  cases k <;> rfl

@[simp] private lemma set_output : update (st src t u r a o) .output q = st src t u r a q := by
  funext k
  cases k <;> rfl

@[simp] private lemma set_fuel (w : ℕ) :
    update (st src t u r a o) .fuel (List.replicate w true) = st src t w r a o := by
  funext k
  cases k <;> rfl

private theorem scan_cons (p b v : Bool) :
    Run prog 1 ⟨some (.scanBit p), v, st src t u (b :: r) a o⟩
      ⟨some (.emit p b), b, st src t u r a o⟩ := by
  rw [← set_scan src t u (b :: r) a o r]
  exact Run.single rfl

private theorem emit_cons (p b : Bool) :
    Run prog 1 ⟨some (.emit p b), b, st src t u r a o⟩
      ⟨some (.scanBit b), (p || b || r.headD false),
        st src t u r ((p || b || r.headD false) :: a) o⟩ := by
  rw [← set_rev src t u r a o ((p || b || r.headD false) :: a)]
  cases r <;> exact Run.single rfl

/- Linear pass invariant: prepend the widened positions to the accumulator in reverse order. -/
theorem scanFrom_run (p v : Bool) :
    Run prog (2 * r.length + 1) ⟨some (.scanBit p), v, st src t u r a o⟩
      ⟨some .rebuild, false, st src t u [] ((passFrom p r).reverse ++ a) o⟩ := by
  induction r generalizing p v a with
  | nil => exact Run.single rfl
  | cons b bs ih =>
    let q := p || b || bs.headD false
    have h₁ := scan_cons src t u bs a o p b v
    have h₂ := emit_cons src t u bs a o p b
    have h₃ := ih (q :: a) b q
    have h := (h₁.trans h₂).trans h₃
    have ht : 1 + 1 + (2 * bs.length + 1) = 2 * (b :: bs).length + 1 := by simp; omega
    simpa only [passFrom, List.reverse_cons, List.append_assoc, List.singleton_append, q,
      ht] using h

/- One complete widening pass, returning to the loop with the result in order on `scan`. -/
theorem widen_run (v : Bool) :
    ∃ v', RunLe prog (3 * r.length + 2) ⟨some (.scanBit false), v, st src t u r [] o⟩
      ⟨some .loop, v', st src t u (widen r) [] o⟩ := by
  have hs := scanFrom_run src t u r [] o false v
  rw [List.append_nil] at hs
  obtain ⟨v', hr⟩ := move_run (M := prog) (a := K.rev) (b := K.scan)
    (self := .rebuild) (next := .loop) rfl (by decide)
    (st src t u [] ((widen r).reverse) o) false
  simp only [st_rev, st_scan, List.length_reverse, length_widen, List.reverse_reverse,
    List.append_nil, set_rev, set_scan] at hr
  exact ⟨v', ((hs.le le_rfl).trans hr).mono (by omega)⟩

private theorem loop_succ (v : Bool) :
    Run prog 1 ⟨some .loop, v, st src t (u + 1) r [] o⟩
      ⟨some (.scanBit false), false, st src t u r [] o⟩ := by
  rw [← set_fuel src t (u + 1) r [] o u]
  exact Run.single rfl

private theorem finish_run (v : Bool) :
    ∃ v', RunLe prog (2 * r.length + 3) ⟨some .loop, v, st src t 0 r [] o⟩
      ⟨some .done, v', initial src t (r ++ o)⟩ := by
  have h₀ : Run prog 1 ⟨some .loop, v, st src t 0 r [] o⟩
      ⟨some .finalRev, false, st src t 0 r [] o⟩ := Run.single rfl
  obtain ⟨v₁, h₁⟩ := move_run (M := prog) (a := K.scan) (b := K.rev)
    (self := .finalRev) (next := .finalOut) rfl (by decide) (st src t 0 r [] o) false
  simp only [st_scan, st_rev, List.append_nil, set_scan, set_rev] at h₁
  obtain ⟨v₂, h₂⟩ := move_run (M := prog) (a := K.rev) (b := K.output)
    (self := .finalOut) (next := .done) rfl (by decide) (st src t 0 [] r.reverse o) v₁
  simp only [st_rev, st_output, List.length_reverse, List.reverse_reverse,
    set_rev, set_output] at h₂
  exact ⟨v₂, (((h₀.le le_rfl).trans h₁).trans h₂).mono (by omega)⟩

private theorem iterate_run (v : Bool) :
    ∃ v', RunLe prog (u * (3 * r.length + 3) + 2 * r.length + 3)
      ⟨some .loop, v, st src t u r [] o⟩ ⟨some .done, v', initial src t (dilate u r ++ o)⟩ := by
  induction u generalizing r v with
  | zero => simpa only [dilate, Nat.zero_mul, Nat.zero_add] using finish_run src t r o v
  | succ u ih =>
    have hs := loop_succ src t u r o v
    obtain ⟨v₁, hw⟩ := widen_run src t u r o false
    obtain ⟨v₂, hi⟩ := ih (widen r) v₁
    simp only [length_widen] at hi
    refine ⟨v₂, (((hs.le le_rfl).trans hw).trans hi).mono ?_⟩
    rw [Nat.succ_mul u (3 * r.length + 3)]
    omega

/- Actual homogeneous TM2 run. The original mask and unary radius are preserved, every
scratch stack is empty, and the output mask is prepended to the supplied suffix. -/
theorem run_dilate (v : Bool) :
    ∃ v', RunLe prog (t * (3 * src.length + 3) + 4 * src.length + 2 * t + 7)
      ⟨some .copyMask, v, initial src t o⟩
      ⟨some .done, v', initial src t (dilate t src ++ o)⟩ := by
  have hm := copy_run (M := prog) (a := K.source) (b := K.scan) (t := K.temp)
    (first := .copyMask) (second := .backMask) (next := .copyRadius) rfl rfl
    (by decide) (by decide) (by decide) (initial src t o) v rfl
  simp only [st_source, st_scan, List.append_nil, set_scan] at hm
  have ht := copy_run (M := prog) (a := K.radius) (b := K.fuel) (t := K.temp)
    (first := .copyRadius) (second := .backRadius) (next := .loop) rfl rfl
    (by decide) (by decide) (by decide) (st src t 0 src [] o) false rfl
  simp only [st_radius, st_fuel, List.replicate_zero, List.length_replicate, List.append_nil,
    set_fuel] at ht
  obtain ⟨v', hi⟩ := iterate_run src t t src o false
  exact ⟨v', ((hm.trans ht).trans hi).mono (by omega)⟩

/- Time-bounded machine realization of the neighborhood characteristic mask. The bound
includes copying the two inputs and emitting the output, also for a zero radius or empty mask. -/
theorem run_neighborhood (v : Bool) :
    ∃ v', RunLe prog (7 * (t + 1) * (src.length + 1))
      ⟨some .copyMask, v, initial src t o⟩
      ⟨some .done, v', initial src t
        ((List.ofFn fun i => decide (i ∈ neighborhood t (seeds src))) ++ o)⟩ := by
  obtain ⟨v', h⟩ := run_dilate src t o v
  rw [dilate_eq_neighborhood] at h
  refine ⟨v', h.mono ?_⟩
  calc
    _ = 3 * (t * src.length) + 5 * t + 4 * src.length + 7 := by ring
    _ ≤ 7 * (t * src.length) + 7 * t + 7 * src.length + 7 := by omega
    _ = _ := by ring

end Cslib.Complexity.ClosestNeighborhoodMask

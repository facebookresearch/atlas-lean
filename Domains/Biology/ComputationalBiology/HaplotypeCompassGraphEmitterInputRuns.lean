/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphEmitterPatternRuns

/-! # Parsing the unary graph input

The input alphabet is tokenized Boolean bits. Rejection leaves the output stack untouched;
this file develops the physical input-reading runs, separately from graph feasibility.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget.EmitMwer

open Turing Function MetaMathlibExt.TM2Program
open Cslib.Complexity.SatVerifier Cslib.Complexity.Karp

/-- The physical input stack corresponding to a Boolean word. -/
def inputBits (xs : List Bool) : List Sym := xs.map Sym.bit

/-- The counter updates performed while reading one true vertex-count bit. -/
def readNTrue (S : ∀ k, List (Γ k)) : ∀ k, List (Γ k) :=
  update (update (update (update (update S .X (S .X).tail) .N (true :: S .N))
    .Nr (true :: S .Nr)) .W (true :: true :: true :: S .W))
    .Kb (true :: true :: true :: true :: S .Kb)

-- An empty vertex-count input rejects without writing to the output.
theorem run_readN_empty (v : Bool) (S : ∀ k, List (Γ k)) (hx : S .X = []) :
    Run prog 1 ⟨some .readN, v, S⟩ ⟨some .done, true, S⟩ := by
  apply Run.single
  simp [prog, readBit, go, TM2.stepAux, hx]

-- One true vertex-count bit increments the real unary counters and consumes that input bit.
theorem run_readN_true (xs : List Bool) (v : Bool) (S : ∀ k, List (Γ k))
    (hx : S .X = inputBits (true :: xs)) :
    Run prog 1 ⟨some .readN, v, S⟩ ⟨some .readN, true, readNTrue S⟩ := by
  apply Run.single
  simp [prog, readBit, go, readNTrue, inputBits, EmitSS.isT, TM2.stepAux, hx]

-- The first false bit closes the vertex count and adds the reference SNP to the width.
theorem run_readN_false (xs : List Bool) (v : Bool) (S : ∀ k, List (Γ k))
    (hx : S .X = inputBits (false :: xs)) :
    Run prog 1 ⟨some .readN, v, S⟩
      ⟨some .vertexLoop, false, update (update S .X (inputBits xs)) .W (true :: S .W)⟩ := by
  apply Run.single
  simp [prog, readBit, go, inputBits, EmitSS.isT, TM2.stepAux, hx]

-- The vertex-count reading state after `n` true bits, with the rest of the input retained.
def prefixState (n : ℕ) (xs : List Bool) : ∀ k, List (Γ k)
  | .X => inputBits xs
  | .N | .Nr => cnt true n
  | .W => cnt true (3 * n)
  | .Kb => cnt true (4 * n)
  | _ => []

private theorem readNTrue_prefix (n : ℕ) (xs : List Bool) :
    readNTrue (prefixState n (true :: xs)) = prefixState (n + 1) xs := by
  funext k
  cases k <;> simp [readNTrue, prefixState, inputBits, cnt, List.replicate_succ, Nat.mul_add]

-- Every true prefix bit is physically consumed, increasing the unary counters.
theorem run_readN_prefix (n i : ℕ) (xs : List Bool) (v : Bool) :
    Run prog n ⟨some .readN, v, prefixState i (cnt true n ++ xs)⟩
      ⟨some .readN, if n = 0 then v else true, prefixState (i + n) xs⟩ := by
  induction n generalizing i v with
  | zero => simpa only [cnt_zero, List.nil_append, Nat.add_zero, ite_true] using
      (Run.zero (M := prog) ⟨some .readN, v, prefixState i xs⟩)
  | succ n ih =>
    have r0 := run_readN_true (cnt true n ++ xs) v (prefixState i (true :: (cnt true n ++ xs))) rfl
    rw [readNTrue_prefix] at r0
    have r1 := ih (i + 1) true
    have rr := r0.trans r1
    convert rr using 1 <;> simp [cnt_succ, Nat.add_comm, Nat.add_left_comm]

/-- The state after reading the vertex-count delimiter: width includes the reference SNP. -/
def vertexStart (n : ℕ) (xs : List Bool) : ∀ k, List (Γ k) :=
  update (prefixState n xs) .W (cnt true (3 * n + 1))

-- A canonical unary count reaches the vertex loop with exact physical counters.
theorem run_readN_count (n : ℕ) (xs : List Bool) (v : Bool) :
    Run prog (n + 1) ⟨some .readN, v, prefixState 0 (cnt true n ++ false :: xs)⟩
      ⟨some .vertexLoop, false, vertexStart n xs⟩ := by
  have r0 := run_readN_prefix n 0 (false :: xs) v
  simp only [Nat.zero_add] at r0
  have r1 := run_readN_false xs (if n = 0 then v else true) (prefixState n (false :: xs)) rfl
  have rr := r0.trans r1
  have he : update (update (prefixState n (false :: xs)) .X (inputBits xs)) .W
      (true :: prefixState n (false :: xs) .W) = vertexStart n xs := by
    funext k
    cases k <;> simp [vertexStart, prefixState, inputBits, cnt_succ]
  rw [he] at rr
  simpa only [Nat.zero_add] using rr

-- A delimiter-free word rejects after every true bit has been consumed.
theorem run_readN_no_delimiter (n : ℕ) (v : Bool) :
    Run prog (n + 1) ⟨some .readN, v, prefixState 0 (cnt true n)⟩
      ⟨some .done, true, prefixState n []⟩ := by
  have r0 := run_readN_prefix n 0 [] v
  simp only [Nat.zero_add] at r0
  have r1 := run_readN_empty (if n = 0 then v else true) (prefixState n []) rfl
  have rr := r0.trans r1
  simpa only [List.append_nil, Nat.zero_add] using rr

end Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget.EmitMwer

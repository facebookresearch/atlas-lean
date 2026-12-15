/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphEmitterRuns

/-! # Preparing and executing one fragment pattern

Each endpoint is a restored unary origin plus a finite offset. The fragment printer retains
all origin counters and the input. This phase has no graph-parser or whole-emitter time claim.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget.EmitMwer

open Turing Function MetaMathlibExt.TM2Program

private theorem pushOffset_eq (s : Side) (n : ℕ) (q : TM2.Stmt Γ Lab Bool) :
    pushOffset s n q = pushList s.key (cnt s.unit n) q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pushOffset, cnt_succ, pushList, List.foldr_cons]
    congr 1

/-- The left offset prepares the right counter; the right offset enters the row printer. -/
def afterOffset (p : Pattern) : Side → Lab
  | .left => .prepare p .right .copy
  | .right => .row p .copyL

-- Constant offsets are part of a finite statement and take one actual TM2 transition.
theorem run_offset (p : Pattern) (s : Side) (n : ℕ) (v : Bool)
    (S : ∀ k, List (Γ k)) (hS : S s.key = cnt s.unit n) :
    Run prog 1 ⟨some (.prepare p s .offset), v, S⟩
      ⟨some (afterOffset p s), v,
        update S s.key (cnt s.unit (n + (p.endpoint s).offset.val))⟩ := by
  have hp : prog (.prepare p s .offset) =
      emit s.key (cnt s.unit (p.endpoint s).offset.val) (afterOffset p s) := by
    cases s <;> exact pushOffset_eq _ _ _
  have hr := emit_run hp v S
  have he : (cnt s.unit (p.endpoint s).offset.val).reverse ++ S s.key =
      cnt s.unit (n + (p.endpoint s).offset.val) := by
    rw [hS]
    change (List.replicate (p.endpoint s).offset.val s.unit).reverse ++
      List.replicate n s.unit = List.replicate (n + (p.endpoint s).offset.val) s.unit
    rw [List.reverse_replicate, List.replicate_append_replicate, Nat.add_comm]
  rw [he] at hr
  exact hr

-- Preparing an endpoint preserves every origin and every other host stack.
theorem run_prepare (p : Pattern) (s : Side) (n : ℕ) (v : Bool)
    (S : ∀ k, List (Γ k))
    (ho : S (p.endpoint s).origin.key = cnt (p.endpoint s).origin.unit n)
    (hs : S s.key = []) (ht : S .T = []) :
    Run prog (2 * n + 3) ⟨some (.prepare p s .copy), v, S⟩
      ⟨some (afterOffset p s), false,
        update S s.key (cnt s.unit (n + (p.endpoint s).offset.val))⟩ := by
  let U := update S s.key (cnt s.unit n)
  have r0 := run_copy p s n v S ho hs ht
  have r1 := run_offset p s n false U (update_self _ _ _)
  have total := r0.trans r1
  have he : update U s.key (cnt s.unit (n + (p.endpoint s).offset.val)) =
      update S s.key (cnt s.unit (n + (p.endpoint s).offset.val)) := by
    exact update_idem _ _ _
  rw [he] at total
  convert total using 1

-- One complete fragment preserves input/origin counters and only appends its row chunk.
theorem run_pattern (p : Pattern) (width nl nr : ℕ) (v : Bool)
    (S : ∀ k, List (Γ k))
    (hol : S (p.endpoint .left).origin.key = cnt (p.endpoint .left).origin.unit nl)
    (hor : S (p.endpoint .right).origin.key = cnt (p.endpoint .right).origin.unit nr)
    (hW : S .W = cnt true width) (hL : S .L = []) (hR : S .R = [])
    (hT : S .T = []) (hA : S .A = []) (hB : S .B = []) (hC : S .C = []) :
    RunLe prog (2 * nl + 2 * nr + 4 * (nl + (p.endpoint .left).offset.val) +
      4 * (nr + (p.endpoint .right).offset.val) + 6 * width + 20)
      ⟨some (.prepare p .left .copy), v, S⟩
      ⟨some (afterPattern p), false, update S .Z
        ((EmitRow.rowChunk width ⟨nl + (p.endpoint .left).offset.val,
          nr + (p.endpoint .right).offset.val, p.same⟩).reverse ++ S .Z)⟩ := by
  let left := nl + (p.endpoint .left).offset.val
  let right := nr + (p.endpoint .right).offset.val
  let S1 := update S .L (cnt true left)
  let S2 := update S1 .R (cnt true right)
  let S3 := update S2 .Z ((EmitRow.rowChunk width ⟨left, right, p.same⟩).reverse ++ S .Z)
  let S4 := update S3 .L []
  have hkey : (p.endpoint .right).origin.key ≠ K.L := by
    cases (p.endpoint .right).origin <;> decide
  have r0 := run_prepare p .left nl v S hol hL hT
  have r1 := run_prepare p .right nr false S1
    (by simpa only [S1, update_of_ne hkey] using hor)
    (by change S1 K.R = []; simpa [S1] using hR) (by simpa [S1] using hT)
  have r2 := run_row p width left right false S2
    (by simpa [S2, S1] using hW) (by simp [S2, S1]) (by simp [S2])
    (by simpa [S2, S1] using hT) (by simpa [S2, S1] using hA)
    (by simpa [S2, S1] using hB) (by simpa [S2, S1] using hC)
  have r3 := run_clear p .left left false S3 (by simp [S3, S2, S1, Side.key, Side.unit])
  have r4 := run_clear p .right right false S4 (by simp [S4, S3, S2, Side.key, Side.unit])
  have total := ((((r0.le le_rfl).trans (r1.le le_rfl)).trans r2).trans
    (r3.le le_rfl)).trans (r4.le le_rfl)
  have he : update S4 .R [] = update S .Z
      ((EmitRow.rowChunk width ⟨left, right, p.same⟩).reverse ++ S .Z) := by
    funext k
    cases k <;> simp [S4, S3, S2, S1, hL, hR]
  change RunLe prog _ ⟨some (.prepare p .left .copy), v, S⟩
    ⟨some (afterPattern p), false, update S4 K.R []⟩ at total
  rw [he] at total
  exact total.mono (by dsimp [left, right]; omega)

-- Endpoint validation and loop detection compare physical unary counters, restoring both.
theorem run_compare (c : Comparison) (m n : ℕ) (v : Bool) (S : ∀ k, List (Γ k))
    (ha : S c.firstKey = cnt c.firstUnit m)
    (hb : S c.secondKey = cnt c.secondUnit n) (hH : S .Hc = []) (hS : S .Sc = []) :
    Run prog (3 * min m n + 3 + (if m = n then 0 else 1))
      ⟨some (.compare c), v, S⟩
      ⟨some (afterComparison c (compare m n)), false, S⟩ := by
  have hp : prog (.compare c) =
      cmpStep c.firstKey c.secondKey .Hc .Sc true true (.compare c)
        (.restore c .lt .first) (.restore c .eq .first) (.restore c .gt .first) := rfl
  have hA (o : Ordering) : prog (.restore c o .first) =
      xfer .Hc [⟨c.firstKey, c.firstUnit⟩]
        (.restore c o .first) (.restore c o .second) := rfl
  have hB (o : Ordering) : prog (.restore c o .second) =
      xfer .Sc [⟨c.secondKey, c.secondUnit⟩]
        (.restore c o .second) (afterComparison c o) := rfl
  exact cmp_run hp hA hB
    (by cases c <;> decide) (by cases c <;> decide) (by cases c <;> decide)
    (by cases c <;> decide) (by cases c <;> decide) (by decide) m n v S ha hb hH hS

end Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget.EmitMwer

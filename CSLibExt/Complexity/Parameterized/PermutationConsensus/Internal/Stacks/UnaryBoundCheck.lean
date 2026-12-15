/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestValidityTools

@[expose] public section

/-! # Nondestructive comparison of unary Bool stacks -/

namespace Cslib.Complexity.UnaryBoundCheck

open Turing Function MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding

/- Preserved inputs and private copies, comparison stacks and copy buffer. -/
inductive K | left | right | workL | workR | cmpL | cmpR | temp
  deriving DecidableEq

instance : Fintype K := Fintype.ofList [.left, .right, .workL, .workR, .cmpL, .cmpR, .temp]
  (by intro k; cases k <;> decide)

/- The comparison leaves its verdict in the return label. -/
inductive Lab | copyL | backL | copyR | backR | compare | inspect
  | clean (b : Bool) | done (b : Bool)
  deriving DecidableEq

instance : Fintype Lab := Fintype.ofList
  [.copyL, .backL, .copyR, .backR, .compare, .inspect, .clean false, .clean true,
    .done false, .done true]
  (by intro k; cases k <;> first | decide | (rename_i b; cases b <;> decide))

/- Consume the longest common unary prefix of two copies, then inspect the left remainder. -/
def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .copyL => moveB .left .temp some id .copyL .backL
  | .backL => splitB .temp .left .workL some id id .backL .copyR
  | .copyR => moveB .right .temp some id .copyR .backR
  | .backR => splitB .temp .right .workR some id id .backR .compare
  | .compare => cmpB .workL .workR .cmpL .cmpR some some id id .compare .inspect .inspect
  | .inspect => .peek .workL (fun _ o => o.isNone) (.goto .clean)
  | .clean b => cleanS [.workL, .workR, .cmpL, .cmpR] (.clean b) (.done b)
  | .done _ => .halt

/- Exact stack contents at a phase boundary. -/
def st (left right wl wr cl cr : List Bool) : K → List Bool
  | .left => left
  | .right => right
  | .workL => wl
  | .workR => wr
  | .cmpL => cl
  | .cmpR => cr
  | .temp => []

/- The two preserved canonical unary words, all other stacks empty. -/
def boundary (l r : ℕ) : K → List Bool :=
  st (List.replicate l true) (List.replicate r true) [] [] [] []

private theorem compare_run (l r : ℕ) :
    RunLe prog (min l r + 2 + (l + r + 1))
      ⟨some .compare, false,
        st (List.replicate l true) (List.replicate r true)
          (List.replicate l true) (List.replicate r true) [] []⟩
      ⟨some (.done (decide (l ≤ r))), false, boundary l r⟩ := by
  let L := List.replicate l true
  let R := List.replicate r true
  let d := min l r
  let V := List.replicate d true
  let A := List.replicate (l - d) true
  let B := List.replicate (r - d) true
  have hL : L = V ++ A := by
    dsimp only [L, V, A]
    rw [← List.replicate_add]
    congr 1
    omega
  have hR : R = V ++ B := by
    dsimp only [R, V, B]
    rw [← List.replicate_add]
    congr 1
    omega
  obtain ⟨u, U, hr, ha, hb, hc, hd, hf⟩ := cmpB_prefix (M := prog) (a := .workL)
    (b := .workR) (ta := .cmpL) (tb := .cmpR) (da := some) (db := some) (ea := id) (eb := id)
    (self := .compare) (eqL := .inspect) (neL := .inspect) rfl (by constructor <;> decide)
    V V A V B false (st L R L R [] []) hL hR rfl rfl
  let T := st L R A B V V
  have he : U = T := by
    funext j
    cases j with
    | workL => exact ha
    | workR => exact hb
    | cmpL => simpa [T, st, V, List.reverse_replicate] using hc
    | cmpR => simpa [T, st, V, List.reverse_replicate] using hd
    | left | right | temp => exact hf _ (by decide) (by decide) (by decide) (by decide)
  rw [he, show V.length = d from List.length_replicate] at hr
  have hZero : l - d = 0 ∨ r - d = 0 := by omega
  have hNo : ¬ ∃ c, A.head?.bind some = some c ∧ B.head?.bind some = some c := by
    rcases hZero with h | h
    · simp [A, h]
    · simp [B, h]
  obtain ⟨v, h₂⟩ := cmpB_last (M := prog) (a := .workL) (b := .workR)
    (ta := .cmpL) (tb := .cmpR) (da := some) (db := some) (ea := id) (eb := id)
    (self := .compare) (eqL := .inspect) (neL := .inspect) rfl u T hNo
  simp only [ite_self] at h₂
  have hEmpty : A.head?.isNone = decide (l ≤ r) := by
    by_cases h : l ≤ r
    · simp [A, d, h]
    · have hp : l - d ≠ 0 := by omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hp
      simp [A, hk, h, List.replicate_succ]
  let ans := decide (l ≤ r)
  have h₃ : Run prog 1 ⟨some .inspect, v, T⟩ ⟨some (.clean ans), ans, T⟩ := by
    apply Run.single
    change (⟨some (.clean A.head?.isNone), A.head?.isNone, T⟩ :
      TM2.Cfg (fun _ : K => Bool) Lab Bool) = _
    rw [hEmpty]
  have h₄ := clean_run (M := prog) (self := .clean ans) (next := .done ans)
    rfl (by decide) (l + r) ans T (by
      intro k hk
      cases k <;> simp_all [T, st, A, B, V] <;> omega)
  have hT : (fun k => if k ∈ [K.workL, .workR, .cmpL, .cmpR] then [] else T k) = boundary l r := by
    funext k
    cases k <;> rfl
  rw [hT] at h₄
  exact (((hr.trans h₂).trans h₃).le (by change d + 1 + 1 ≤ d + 2; omega)).trans h₄

/- Linear bound for copying, comparison, and clearing comparison scratch. -/
def time (l r : ℕ) : ℕ := 4 * l + 4 * r + 7

/- Exact `l ≤ r` verdict, with both unary inputs and their complete layout restored. -/
theorem run (l r : ℕ) (v : Bool) :
    RunLe prog (time l r) ⟨some .copyL, v, boundary l r⟩
      ⟨some (.done (decide (l ≤ r))), false, boundary l r⟩ := by
  let L := List.replicate l true
  let R := List.replicate r true
  let S := boundary l r
  let T := st L R L [] [] []
  have h₁ := ClosestValidityTools.copy_run (M := prog) (a := .left) (b := .workL) (t := .temp)
    (first := .copyL) (second := .backL) (next := .copyR) rfl rfl
    (by decide) (by decide) (by decide) S v rfl
  have hT : update S .workL (S .left ++ S .workL) = T := by
    funext j
    cases j <;> simp [S, T, st, boundary, L, R]
  rw [hT, show (S .left).length = l from List.length_replicate] at h₁
  have h₂ := ClosestValidityTools.copy_run (M := prog) (a := .right) (b := .workR) (t := .temp)
    (first := .copyR) (second := .backR) (next := .compare) rfl rfl
    (by decide) (by decide) (by decide) T false rfl
  have hU : update T .workR (T .right ++ T .workR) = st L R L R [] [] := by
    funext j
    cases j <;> simp [T, st]
  rw [hU, show (T .right).length = r from List.length_replicate] at h₂
  exact ((h₁.trans h₂).trans (compare_run l r)).mono (by unfold time; omega)

end Cslib.Complexity.UnaryBoundCheck

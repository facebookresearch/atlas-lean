/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Input.ClosestAssembly

@[expose] public section

/-! # Compiling a local CLOSEST search into the target time theorem -/

namespace Cslib.Complexity.ClosestAssembly

open _root_.Turing Function Polynomial
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open PermutationConsensus

set_option autoImplicit false

private theorem degree_le_row_bits (rs : List (List ℕ)) :
    (rs.headD []).length ≤ (bitEncode rs).length := by
  cases rs with
  | nil => decide
  | cons r rs =>
    have hr := PolynomialEncoding.decoded_list_length_le (bitDecode_bitEncode r)
    change r.length ≤ (delimit (bitEncode r) ++ bitEncode rs).length
    rw [List.length_append, length_delimit]
    omega

/- The local search receives at most four bits or unary cells per raw input bit. -/
theorem size_le {w : List Bool} {rs : List (List ℕ)} {d : ℕ}
    (h : bitDecode (α := Instance) w = some (rs, d)) : size rs d ≤ 4 * w.length := by
  have h₁ := (ClosestNormalize.output_length_le h).1
  have h₂ := degree_le_row_bits rs
  unfold size
  omega

private theorem eval_mono (q : Polynomial ℕ) {n k : ℕ} (h : n ≤ k) : q.eval n ≤ q.eval k := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval_add] using Nat.add_le_add hp hq
  | monomial j c =>
    simp only [eval_monomial]
    gcongr

/- Polynomial for normalization, validity, branching, and the final TM2 halt. -/
noncomputable def preprocessPoly : Polynomial ℕ :=
  let y : Polynomial ℕ := 2 * X
  8 * X + 5 + ((30 * (y + 1) ^ 2 * y + 12 * y + 11) * y + 8 * y + 11) + 2

/- Evaluation is the exact numerical preprocessing budget including the terminal step. -/
theorem preprocessPoly_eval (n : ℕ) : preprocessPoly.eval n = preCost n + 1 := by
  simp [preprocessPoly, preCost, ClosestRowsCheck.bound, ClosestRowsCheck.turnCost,
    ClosestRowCheck.tick, Nat.add_assoc]

/- Final polynomial absorbs constant-factor TM2 simulation and the explicit linear tape I/O. -/
noncomputable def timePoly (coeff : ℕ) (q : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C coeff * (preprocessPoly + q.comp (4 * X)) + 2 * X + 6

private theorem timePoly_eval (coeff : ℕ) (q : Polynomial ℕ) (n : ℕ) :
    (timePoly coeff q).eval n = coeff * (preCost n + 1 + q.eval (4 * n)) + 2 * n + 6 := by
  simp [timePoly, preprocessPoly_eval, eval_comp]

private theorem absorb (coeff pre search io f : ℕ) (hf : 1 ≤ f) :
    coeff * (pre + search * f) + io ≤ (coeff * (pre + search) + io) * f := by
  have hp : coeff * pre ≤ coeff * pre * f := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (coeff * pre) hf
  have hi : io ≤ io * f := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left io hf
  calc
    coeff * (pre + search * f) + io = coeff * pre + (coeff * search) * f + io := by ring
    _ ≤ coeff * pre * f + (coeff * search) * f + io * f := by omega
    _ = (coeff * (pre + search) + io) * f := by ring

private theorem layout_blank {m : Move} {s : ℕ} {A : Type} (P : Search m s A) (i : K s) :
    layout P [] [] 0 i = [] := by
  cases i with
  | work i => simp [layout, searchInput]
  | norm | valid => rfl

/- Assuming a finite local search with `Search.runs`, the conclusion is precisely the
`closest_time` conclusion for the same metric. Preprocessing handles all raw inputs, including
malformed frames and ill-formed rows, and the search is called only on valid canonical inputs. -/
theorem closest_time_of_search (m : Move) {s : ℕ} {A : Type} [Finite A] (P : Search m s A) :
    ∃ (k states c : ℕ) (p : Polynomial ℕ) (tm : _root_.Turing.MultiTapeTM k Bool (Fin states)),
      ∀ w,
        let d := ((bitDecode (α := Instance) w).map Prod.snd).getD 0
        tm.Computes w [language (.moves m) .closest none w] ∧
          tm.RunsInTime w (p.eval w.length * (d + 2) ^ (c * (d + 1))) := by
  classical
  let _ := Fintype.ofFinite A
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin (K s)
  let E : SEmb (fun _ : K s => Bool) (fun _ : Fin k => Bool) := ⟨e, e.injective, fun _ => .refl _⟩
  let M : Lab A → TM2ToMultiTape.Stmt k (Lab A) Bool := fun l => mapS E id (prog P l)
  have emb : Embeds E id (prog P) M := fun _ => Or.inl rfl
  let i := e inputStack
  let j := e (.work P.output)
  obtain ⟨states, C, tm, htm⟩ := TM2ToMultiTape.exists_finMachine M entry false i j
  refine ⟨k, states, P.c, timePoly C P.q, tm, fun w => ?_⟩
  let d := ((bitDecode (α := Instance) w).map Prod.snd).getD 0
  let f := factor P.c d
  let y := [language (.moves m) .closest none w]
  let budget := P.q.eval (4 * w.length) * f
  have hbudget (rs : List (List ℕ)) (d' : ℕ)
      (h : bitDecode (α := Instance) w = some (rs, d')) :
      P.q.eval (size rs d') * factor P.c d' ≤ budget := by
    have hd : d = d' := by simp [d, h]
    simpa only [budget, f, hd] using
      Nat.mul_le_mul_right (factor P.c d') (eval_mono P.q (size_le h))
  obtain ⟨v, S, hr, hout⟩ := run_to_done P w budget (fun rs d' h _ => hbudget rs d' h)
  have hin : Agree E (initial P w) (TM2ToMultiTape.loaded i w) := by
    intro a
    by_cases h : a = inputStack
    · subst a
      simp [E, i, TM2ToMultiTape.loaded, initial]
    · have he : e a ≠ i := e.injective.ne h
      simp [E, i, TM2ToMultiTape.loaded, initial, update_of_ne he, update_of_ne h, layout_blank]
  obtain ⟨U, ht, hu, _⟩ := runLe_embed id emb hr hin
  have hlast : RunLe M 1 ⟨some .done, v, U⟩ ⟨none, v, U⟩ := (Run.single rfl).le le_rfl
  let last : TM2ToMultiTape.StackCfg k (Lab A) Bool := ⟨none, v, U⟩
  have hfinal : RunLe M (preCost w.length + 1 + budget)
      ⟨some entry, false, TM2ToMultiTape.loaded i w⟩ last :=
    (ht.trans hlast).mono (by omega)
  have houtput : last.stk j = y := by
    simpa [E, j, last, hout, y] using hu (.work P.output)
  obtain ⟨htime, hcompute⟩ := htm w (preCost w.length + 1 + budget) last hfinal rfl
  rw [houtput] at htime hcompute
  refine ⟨hcompute, htime.mono ?_⟩
  change C * (preCost w.length + 1 + budget) + TM2ToMultiTape.ioCost w y ≤
    (timePoly C P.q).eval w.length * f
  have hf : 1 ≤ f := Nat.succ_le_of_lt (Nat.pow_pos (by omega))
  rw [timePoly_eval, TM2ToMultiTape.ioCost_eq]
  change C * (preCost w.length + 1 + P.q.eval (4 * w.length) * f) +
    (2 * (w.length + 1) + 4) ≤
      (C * (preCost w.length + 1 + P.q.eval (4 * w.length)) + 2 * w.length + 6) * f
  rw [show 2 * (w.length + 1) + 4 = 2 * w.length + 6 by omega,
    Nat.add_assoc (C * _)]
  exact absorb C (preCost w.length + 1) (P.q.eval (4 * w.length)) (2 * w.length + 6) f hf

end Cslib.Complexity.ClosestAssembly

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Program.Decider

import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

/-!
# The value of the decider

`eval_mainT`: if the parameters meet `DeciderSpec`, the value of `mainT` is that of
`reingoldSearch` on the decoded instance (and `0` on inputs that do not decode).
-/

@[expose] public section

namespace Cslib.Complexity.USTCON.Program

open Tm MathlibExt.Combinatorics MathlibExt.Combinatorics.RotationMap
open MetaMathlibExt.BitstringEncoding

/-- **Value of the decider.** If the parameters meet `DeciderSpec` on `x`, the value of
`mainT` on `x` is `reingoldSearch H hd (numLevels d 2 |x|) (walkLength d 2 |x|) i` (as `0` or
`1`) if `x` decodes to the instance `i`, and `0` otherwise. -/
theorem eval_mainT {d : ℕ} (hd : 2 ≤ d) (H : RotationMap (Fin (d ^ 4)) (Fin d))
    {wf srcLt tgtLt srcEq fd : Tm 0} {tg : Tm 1} {rot : Tm 3} {x : List Bool} {B : ℕ}
    (hs : DeciderSpec hd H wf srcLt tgtLt srcEq fd tg rot x B) (env : Fin 0 → ℕ) :
    eval (mainT d wf srcLt tgtLt srcEq fd tg rot) x env =
      (match bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ × ℕ) x with
        | some i => reingoldSearch H hd (numLevels d 2 x.length) (walkLength d 2 x.length) i
        | none => false).toNat := by
  have henv : env = Fin.elim0 := by funext i; exact i.elim0
  subst henv
  rcases hdec : bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ × ℕ) x with _ | ⟨n, E, s, t⟩
  · have hw : wellFormed x = false := bitDecode_eq_none_iff.1 hdec
    simp [mainT, hs.wf_eq, hw]
  have hw : wellFormed x = true := wellFormed_iff.2 ⟨_, hdec⟩
  have hD := hs.decoded hdec
  have h1 := hD.srcLt_eq
  have h2 := hD.tgtLt_eq
  have h3 := hD.srcEq_eq
  have h4 := hD.fd_eq
  have h5 := hD.tg_eq
  obtain ⟨enc, hR⟩ := hD.rot
  have hmk := hR.enc_mk
  have hbase := hR.enc_base
  have hrot := hR.rot_eq
  have hM : Nat.clog 2 (2 * x.length * (d ^ 4) ^ (numLevels d 2 x.length)) + 1 = walkLength d 2 x.length := rfl
  -- The search part.
  have hsearch : ∀ c (hc : c < 2 * E.length),
      eval (searchT d tg rot) x ![(numLevels d 2 x.length), walkLength d 2 x.length, c] =
        ((labelLists (allLabels d) (walkLength d 2 x.length)).any fun ls =>
          let y := ReingoldVertex.base (numLevels d 2 x.length)
            ((reingoldFamily (dartGraph n E (lab0 hd) (lab1 hd)) H (labelEquiv d) (numLevels d 2 x.length)).walkEnd
              (ReingoldVertex.mk (⟨c, hc⟩ : Fin (2 * E.length)) (⟨0, pow_pos (by omega) 4⟩ : Fin (d ^ 4)) (numLevels d 2 x.length)) ls)
          dartValid n E y && dartValue E y == t).toNat := by
    intro c hc
    have hd0 : 0 < d := by omega
    set G := reingoldFamily (dartGraph n E (lab0 hd) (lab1 hd)) H (labelEquiv d) (numLevels d 2 x.length)
    have hK : 0 < (d ^ 4) ^ (numLevels d 2 x.length) := pow_pos (pow_pos hd0 4) (numLevels d 2 x.length)
    have hcheck : ∀ u, eval (checkT d tg rot) x ![(numLevels d 2 x.length), walkLength d 2 x.length, c, u] =
        (dartValid n E (Fin.val <| ReingoldVertex.base (numLevels d 2 x.length) (G.walkEnd (ReingoldVertex.mk (⟨c, hc⟩ : Fin (2 * E.length))
          (⟨0, pow_pos (by omega) 4⟩ : Fin (d ^ 4)) (numLevels d 2 x.length)) (digitLabels hd0 (walkLength d 2 x.length) u))) &&
          dartValue E (Fin.val <| ReingoldVertex.base (numLevels d 2 x.length) (G.walkEnd (ReingoldVertex.mk (⟨c, hc⟩ : Fin (2 * E.length))
          (⟨0, pow_pos (by omega) 4⟩ : Fin (d ^ 4)) (numLevels d 2 x.length)) (digitLabels hd0 (walkLength d 2 x.length) u))) ==
            t).toNat := by
      intro u
      have hdig : ((List.range (walkLength d 2 x.length)).map fun i =>
          u / (d * d) ^ i % (d * d)) =
          (digitLabels hd0 (walkLength d 2 x.length) u).map (labNum d) := by
        simp only [digitLabels, List.map_map]
        refine List.map_congr_left fun i _ => ?_
        simp only [Function.comp_apply]
        rw [labNum_labOfNum hd0 (Nat.mod_lt _ (Nat.mul_pos hd0 hd0))]
      have hwalk : walkFold (fun V L => eval rot x ![(numLevels d 2 x.length), V, L]) (d * d) u (c * (d ^ 4) ^ (numLevels d 2 x.length))
          (walkLength d 2 x.length) = enc (G.walkEnd (ReingoldVertex.mk (⟨c, hc⟩ : Fin (2 * E.length))
            (⟨0, pow_pos (by omega) 4⟩ : Fin (d ^ 4)) (numLevels d 2 x.length)) (digitLabels hd0 (walkLength d 2 x.length) u)) := by
        rw [walkFold, hdig, ← foldl_enc G enc (fun V L => eval rot x ![(numLevels d 2 x.length), V, L]) (labNum d)
          (fun w l => hrot w l), hmk]
      have hy := (ReingoldVertex.base (numLevels d 2 x.length) (G.walkEnd (ReingoldVertex.mk (⟨c, hc⟩ : Fin (2 * E.length))
          (⟨0, pow_pos (by omega) 4⟩ : Fin (d ^ 4)) (numLevels d 2 x.length)) (digitLabels hd0 (walkLength d 2 x.length) u))).2
      simp only [checkT, eval_app, eval_divT, eval_powT, eval_walkT]
      simp
      rw [hwalk, ← hbase]
      refine (congrArg (fun f => eval tg x f) ?_).trans (h5 _ hy)
      funext j
      fin_cases j
      rfl
    rw [eval_searchT']
    have key := any_labelLists_iff hd0 (walkLength d 2 x.length) fun ls =>
      let y := ReingoldVertex.base (numLevels d 2 x.length) (G.walkEnd (ReingoldVertex.mk (⟨c, hc⟩ : Fin (2 * E.length))
        (⟨0, pow_pos (by omega) 4⟩ : Fin (d ^ 4)) (numLevels d 2 x.length)) ls)
      dartValid n E y && dartValue E y == t
    by_cases hex : ∃ u < (d * d) ^ walkLength d 2 x.length,
        eval (checkT d tg rot) x ![(numLevels d 2 x.length), walkLength d 2 x.length, c, u] ≠ 0
    · have hany : ((labelLists (allLabels d) (walkLength d 2 x.length)).any fun ls =>
          let y := ReingoldVertex.base (numLevels d 2 x.length) (G.walkEnd (ReingoldVertex.mk (⟨c, hc⟩ : Fin (2 * E.length))
            (⟨0, pow_pos (by omega) 4⟩ : Fin (d ^ 4)) (numLevels d 2 x.length)) ls)
          dartValid n E y && dartValue E y == t) = true := by
        obtain ⟨u, hu, h⟩ := hex
        refine key.2 ⟨u, hu, ?_⟩
        rw [hcheck] at h
        simpa using h
      rw [if_pos hex, hany]
      rfl
    · have hany : ((labelLists (allLabels d) (walkLength d 2 x.length)).any fun ls =>
          let y := ReingoldVertex.base (numLevels d 2 x.length) (G.walkEnd (ReingoldVertex.mk (⟨c, hc⟩ : Fin (2 * E.length))
            (⟨0, pow_pos (by omega) 4⟩ : Fin (d ^ 4)) (numLevels d 2 x.length)) ls)
          dartValid n E y && dartValue E y == t) = false := by
        rw [← Bool.not_eq_true, key]
        rintro ⟨u, hu, h⟩
        refine hex ⟨u, hu, ?_⟩
        rw [hcheck]
        simpa using h
      rw [if_neg hex, hany]
      rfl
  -- The first dart.
  have hfirst : eval (ite (closed fd) (app (searchT d tg rot)
      ![v 0, v 1, sub (closed fd) (const 1)]) (const 0) : Tm 2) x
        ![(numLevels d 2 x.length), walkLength d 2 x.length] =
      (match firstDart n E s with
        | none => false
        | some c =>
          if hc : c < 2 * E.length then
            (labelLists (allLabels d) (walkLength d 2 x.length)).any fun ls =>
              let y := ReingoldVertex.base (numLevels d 2 x.length)
                ((reingoldFamily (dartGraph n E (lab0 hd) (lab1 hd)) H (labelEquiv d) (numLevels d 2 x.length)).walkEnd
                  (ReingoldVertex.mk (⟨c, hc⟩ : Fin (2 * E.length)) (⟨0, pow_pos (by omega) 4⟩ : Fin (d ^ 4)) (numLevels d 2 x.length)) ls)
              dartValid n E y && dartValue E y == t
          else false).toNat := by
    rcases hf : firstDart n E s with _ | c
    · simp [h4, hf]
    · have hc : c < 2 * E.length := by
        have := (findUp_eq_some_iff.1 (show findUp _ 0 (2 * E.length) = some c from hf)).2.1
        omega
      have hargs : (fun i : Fin 3 => eval ((![v 0, v 1, sub (closed fd) (const 1)] : Fin 3 → Tm 2) i)
          x ![(numLevels d 2 x.length), walkLength d 2 x.length]) = ![(numLevels d 2 x.length), walkLength d 2 x.length, c] := by
        funext i; fin_cases i <;> simp [h4, hf]
      simp only [eval_ite, eval_closed, h4, hf, Nat.add_one_ne_zero, ite_false, eval_app, hargs,
        dif_pos hc]
      exact hsearch c hc
  simp only [mainT, eval_ite, hs.wf_eq, hw, Bool.toNat_true, Nat.one_ne_zero, ite_false, eval_app]
  have hargs : (fun i : Fin 2 => eval ((![levelsT d, app (walkLenT d) ![levelsT d]] : Fin 2 → Tm 0) i)
      x Fin.elim0) = ![(numLevels d 2 x.length), walkLength d 2 x.length] := by
    funext i; fin_cases i <;> simp [← hM, numLevels]
  rw [hargs]
  simp only [coreT, eval_app, eval_andT, eval_orT, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, eval_closed, h1, h2, h3, hfirst]
  simp only [toNat_and, toNat_or, reingoldSearch, Bool.and_assoc]
  rfl

end Cslib.Complexity.USTCON.Program

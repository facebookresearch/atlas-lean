/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Program.Compile
public import CSLibExt.Computability.Complexity.USTCON.Program.DeciderEval
public import CSLibExt.Computability.Complexity.USTCON.Program.DeciderBound
public import CSLibExt.Computability.Complexity.USTCON.Program.Dart
public import CSLibExt.Computability.Complexity.USTCON.Program.Rotation
public import CSLibExt.Computability.Complexity.USTCON.Program.Poly
public import CSLibExt.Computability.Complexity.LogReg.LogSpace

/-!
# Undirected s-t connectivity by a log-space register program

O. Reingold, *Undirected connectivity in log-space*, J. ACM 55 (2008), Article 17: for a
`(d⁴, d, 1/16)`-graph `H` with `2 ≤ d`, the term `ustconT H` (the decider `mainT` with the input
terms of `Program.InputCheck` and `Program.Dart` and the rotation term of `Program.Rotation`)
decides the decoded instances of undirected `s`-`t` connectivity, and all values it computes on
an input of length `n` are below a bound polynomial in `n` (`totalBound`). Compiled to a
register program (`Tm.exists_program`), it runs within the register bound
`2 ^ (c ⌊log₂ (n + 1)⌋ + c)`.

## Main definitions

* `Cslib.Complexity.USTCON.Program.ustconT`: the decider as a term.

## Main results

* `Cslib.Complexity.USTCON.Program.exists_program_ustcon`: a register program decides the
  decoded instances of `ustconSpec` with registers below `2 ^ (c ⌊log₂ (|x| + 1)⌋ + c)`, which is
  the hypothesis of `Cslib.Complexity.LogReg.mem_LogSpace_of_exec`.
* `Cslib.Complexity.USTCON.Program.mem_LogSpace_ustcon`: the decision problem of the decoded
  instances of `ustconSpec` is in `LogSpace`.
-/

@[expose] public section

namespace Cslib.Complexity.USTCON.Program

open Tm MathlibExt.Combinatorics MathlibExt.Combinatorics.RotationMap
open MetaMathlibExt.BitstringEncoding

/-- **The decider term.** `mainT` with the input terms `wellFormedT`, `srcLtT`, `tgtLtT`,
`srcEqTgtT`, `firstDartT`, `targetT` and the rotation term of Reingold's family over the dart
graph with base step `dartStepT d` and the table `hTable H` of `H` (its vertex component). -/
noncomputable def ustconT {d : ℕ} (H : RotationMap (Fin (d ^ 4)) (Fin d)) : Tm 0 :=
  mainT d wellFormedT srcLtT tgtLtT srcEqTgtT firstDartT targetT
    (rotT d (hTable H) (dartStepT d) 0)

/-- **The total size bound.** For inputs of length `n`: `sizeBound d n` plus the bounds needed
by the input terms and by the rotation term. -/
def totalBound (d n : ℕ) : ℕ :=
  sizeBound d n + 32 * (n + 1) + (2 * n + 1) * (2 * d ^ 5) ^ (numLevels d 2 n + 1) + d * d + 1

theorem logBound_numLevels (d : ℕ) : LogBound fun n => numLevels d 2 n :=
  (LogBound.clog ((PolyBound.const (2 * d ^ 2)).mul
    (((PolyBound.const 2).mul PolyBound.id).pow_const 2))).mul_left 4

theorem logBound_walkLength (d : ℕ) : LogBound fun n => walkLength d 2 n :=
  (LogBound.clog (((PolyBound.const 2).mul PolyBound.id).mul
    (PolyBound.pow (d ^ 4) (logBound_numLevels d)))).add (LogBound.const 1)

/-- **The total size bound is polynomial.** -/
theorem polyBound_totalBound (d : ℕ) : PolyBound (totalBound d) := by
  have hℓ := logBound_numLevels d
  have hM := logBound_walkLength d
  have hK := PolyBound.pow (d ^ 4) hℓ
  have h2n := (PolyBound.const 2).mul PolyBound.id
  have hS : PolyBound (sizeBound d) :=
    (((((((((((PolyBound.const 8).mul ((PolyBound.const (2 * d ^ 2)).mul
      (h2n.pow_const 2))).add ((PolyBound.const 8).mul (h2n.mul hK))).add
      ((PolyBound.const 8).mul hK)).add (PolyBound.const (8 * d ^ 4))).add
      (PolyBound.const (8 * d ^ 2))).add
      ((PolyBound.const 16).mul (PolyBound.pow (d * d) (hM.add (LogBound.const 1))))).add
      ((PolyBound.const 8).mul hℓ.polyBound)).add ((PolyBound.const 8).mul hM.polyBound)).add
      ((PolyBound.const 16).mul PolyBound.id)).add (PolyBound.const 16))
  exact (((hS.add ((PolyBound.const 32).mul (PolyBound.id.add (PolyBound.const 1)))).add
    ((h2n.add (PolyBound.const 1)).mul
      (PolyBound.pow (2 * d ^ 5) (hℓ.add (LogBound.const 1))))).add
    (PolyBound.const (d * d))).add (PolyBound.const 1)

/-- **The parameters of the decider meet their specification.** On every input `x` and for
every `B ≥ totalBound d |x|`. -/
theorem deciderSpec_ustcon {d : ℕ} (hd : 2 ≤ d) (H : RotationMap (Fin (d ^ 4)) (Fin d))
    (x : List Bool) {B : ℕ} (hB : totalBound d x.length ≤ B) :
    DeciderSpec hd H wellFormedT srcLtT tgtLtT srcEqTgtT firstDartT targetT
      (rotT d (hTable H) (dartStepT d) 0) x B := by
  unfold totalBound at hB
  have hB32 : 32 * (x.length + 1) ≤ B := by omega
  have hdd : d * d ≤ B := by omega
  refine ⟨eval_wellFormedT _, bounded_wellFormedT hB32, fun {n s t E} hdec => ?_⟩
  have hE : edgeCount x = E.length := edgeCount_eq_of_bitDecode hdec
  have hEx : E.length ≤ x.length := hE ▸ edgeCount_le x
  have hb : ∀ (v : Fin (2 * E.length)) (l : Fin d × Fin d),
      eval (dartStepT d 0) x ![v.val, labNum d l] =
          ((dartGraph n E (lab0 hd) (lab1 hd)).rot (v, l)).1.val ∧
        eval (dartStepT d 1) x ![v.val, labNum d l] =
          labNum d ((dartGraph n E (lab0 hd) (lab1 hd)).rot (v, l)).2 :=
    fun v l => ⟨eval_dartStepT_zero hd hdec v.2 l, eval_dartStepT_one hd hdec v.2 l⟩
  have hbB : ∀ v < 2 * E.length, ∀ l < d * d, ∀ j,
      Bounded B x (dartStepT d j) ![v, l] :=
    fun v hv l hl j => bounded_dartStepT hB32 hdd hd (by rw [hE]; exact hv) hl j
  have hR : (2 * E.length + 1) * (2 * d ^ 5) ^ (numLevels d 2 x.length + 1) ≤ B := by
    have : (2 * E.length + 1) * (2 * d ^ 5) ^ (numLevels d 2 x.length + 1) ≤
        (2 * x.length + 1) * (2 * d ^ 5) ^ (numLevels d 2 x.length + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  exact
    { srcLt_eq := eval_srcLtT_of_bitDecode hdec _
      tgtLt_eq := eval_tgtLtT_of_bitDecode hdec _
      srcEq_eq := eval_srcEqTgtT_of_bitDecode hdec _
      fd_eq := eval_firstDartT hdec _
      tg_eq := fun y _ => eval_targetT hdec y
      srcLt_bdd := bounded_srcLtT hB32
      tgtLt_bdd := bounded_tgtLtT hB32
      srcEq_bdd := bounded_srcEqTgtT hB32
      fd_bdd := bounded_firstDartT hB32
      tg_bdd := fun y hy => bounded_targetT hB32 (by rw [hE]; exact hy)
      exists_enc := ⟨vtxNum (numLevels d 2 x.length),
        { enc_mk := fun c => vtxNum_mk c _ _
          enc_base := fun w => val_base _ w
          enc_lt := fun w => vtxNum_lt _ w
          rot_eq := fun w l => (eval_rotT hd H hb _ w l).1
          rot_bdd := fun w l => bounded_rotT hd H hb hbB hR w l 0 }⟩ }

open Classical in
/-- **Undirected s-t connectivity by a log-space register program.** Let `H` be a
`(d⁴, d, 1/16)`-graph with `2 ≤ d`. There are a register program `p` over `R` registers, an
output register `iOut` and `c ∈ ℕ` such that on every input `x`, `p` started with all registers
`0` terminates with all registers below `2 ^ (c ⌊log₂ (|x| + 1)⌋ + c)` along the run, and
`r_iOut ≠ 0` at the end exactly when `x` decodes to an instance `i` with `ustconSpec i`. -/
theorem exists_program_ustcon {d : ℕ} (hd : 2 ≤ d) (H : RotationMap (Fin (d ^ 4)) (Fin d))
    (hH : H.IsNDLambdaGraph (1 / 16)) :
    ∃ (R : ℕ) (p : LogReg.Stmt R) (iOut : Fin R) (c : ℕ), ∀ x : List Bool, ∃ σ',
      LogReg.Exec x (2 ^ (c * Nat.log 2 (x.length + 1) + c)) p (fun _ => 0) σ' ∧
      ((match bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ × ℕ) x with
        | some i => decide (ustconSpec i)
        | none => false) = true ↔ σ' iOut ≠ 0) := by
  obtain ⟨R, p, iOut, hp⟩ := Tm.exists_program (ustconT H)
  obtain ⟨c, hc⟩ := (polyBound_totalBound d).exists_le
  refine ⟨R, p, iOut, c, fun x => ?_⟩
  have hB := hc x.length
  have hs := deciderSpec_ustcon hd H x hB
  have hsize : sizeBound d x.length < 2 ^ (c * Nat.log 2 (x.length + 1) + c) := by
    unfold totalBound at hB; omega
  obtain ⟨σ', he, hv⟩ := hp x _ (bounded_mainT hd H hs hsize)
  refine ⟨σ', he, ?_⟩
  rw [hv, ustconT, eval_mainT hd H hs]
  rcases hdec : bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ × ℕ) x with _ | ⟨n, E, s, t⟩
  · simp
  · have hle : E.length ≤ x.length := edgeCount_eq_of_bitDecode hdec ▸ edgeCount_le x
    have key := reingoldDecideAux_iff H hd hH (le_refl 2) (n, E, s, t) hle
    rw [reingoldDecideAux_eq_reingoldSearch] at key
    simp only
    cases h : reingoldSearch H hd (numLevels d 2 x.length) (walkLength d 2 x.length)
      (n, E, s, t) <;> simp_all

open Classical in
/-- **Undirected s-t connectivity is in `LogSpace`, given a base expander.** For a
`(d⁴, d, 1/16)`-graph `H` with `2 ≤ d`, the function that decodes an instance from the input and
tests `ustconSpec` (false on inputs that do not decode) is in `LogSpace`. -/
theorem mem_LogSpace_ustcon {d : ℕ} (hd : 2 ≤ d) (H : RotationMap (Fin (d ^ 4)) (Fin d))
    (hH : H.IsNDLambdaGraph (1 / 16)) :
    (fun x : List Bool => match bitDecode (α := ℕ × List (ℕ × ℕ) × ℕ × ℕ) x with
      | some i => decide (ustconSpec i)
      | none => false) ∈ Cslib.Complexity.Classes.LogSpace := by
  obtain ⟨R, p, iOut, c, h⟩ := exists_program_ustcon hd H hH
  exact LogReg.mem_LogSpace_of_exec _ p iOut c fun x => h x

end Cslib.Complexity.USTCON.Program

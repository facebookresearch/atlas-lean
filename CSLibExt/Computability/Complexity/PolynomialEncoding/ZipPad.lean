/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.Complexity
import CSLibExt.Computability.Complexity.Host
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.BitOps
import Mathlib.Tactic.FinCases

/-!
# Polynomial-time interleaving of two bit strings

For bit strings `c` and `d`, `interleave c d` lists `c₀, d₀, c₁, d₁, …` up to the length of the
longer string, reading a missing bit as `false`. The raw function `zipPad` sends the raw bit
string `delimit c ++ d` to `interleave c d` and is computable in polynomial time
(`isPolyTime_zipPad`). Followed by finite-state scans, it gives binary arithmetic and length
comparisons.

The work is done by a component machine with four stacks, run by the reduction host
(`Cslib.Complexity.Host.isPolyTime_reduction`): it moves the payload `c` of the self-delimited
block to a scratch stack, moves it back into its order onto a third stack, pops the third stack and
the input stack together while one of them is nonempty, pushing the two bits, and moves the result
to the output stack.
-/

public section

namespace Cslib.Complexity.PolynomialEncoding.ZipPad

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program Function
open _root_.Turing Cslib.Complexity

/- **Interleaving with padding.** The bits `c₀, d₀, c₁, d₁, …` of two bit strings, up to the
length of the longer one, a missing bit read as `false`. -/
@[expose] def interleave : List Bool → List Bool → List Bool
  | [], [] => []
  | [], b :: d => false :: b :: interleave [] d
  | a :: c, [] => a :: false :: interleave c []
  | a :: c, b :: d => a :: b :: interleave c d

@[simp] theorem interleave_nil_nil : interleave [] [] = [] := by simp [interleave]
@[simp] theorem interleave_nil_cons (b : Bool) (d : List Bool) :
    interleave [] (b :: d) = false :: b :: interleave [] d := by simp [interleave]
@[simp] theorem interleave_cons_nil (a : Bool) (c : List Bool) :
    interleave (a :: c) [] = a :: false :: interleave c [] := by simp [interleave]
@[simp] theorem interleave_cons_cons (a b : Bool) (c d : List Bool) :
    interleave (a :: c) (b :: d) = a :: b :: interleave c d := by simp [interleave]

theorem length_interleave : ∀ c d : List Bool,
    (interleave c d).length = 2 * max c.length d.length
  | [], [] => by simp
  | [], b :: d => by
    simp only [interleave, List.length_cons, length_interleave [] d, List.length_nil]
    omega
  | a :: c, [] => by
    simp only [interleave, List.length_cons, length_interleave c [], List.length_nil]
    omega
  | a :: c, b :: d => by
    simp only [interleave, List.length_cons, length_interleave c d]
    omega

/- The payload of the first self-delimited block of a raw bit string, and the rest after it. -/
@[expose] def splitDelim : List Bool → List Bool × List Bool
  | true :: b :: r => (b :: (splitDelim r).1, (splitDelim r).2)
  | false :: r => ([], r)
  | _ => ([], [])

theorem splitDelim_delimit_append (c d : List Bool) :
    splitDelim (delimit c ++ d) = (c, d) := by
  induction c with
  | nil => rfl
  | cons b c ih => simp [delimit, splitDelim, ih]

theorem length_splitDelim_le : ∀ x : List Bool,
    (splitDelim x).1.length + (splitDelim x).2.length ≤ x.length
  | true :: b :: r => by
    have := length_splitDelim_le r
    simp [splitDelim]
    omega
  | false :: r => by simp [splitDelim]
  | [true] => by simp [splitDelim]
  | [] => by simp [splitDelim]

/- **Raw interleaving.** The raw bit string `delimit c ++ d` goes to `interleave c d`. -/
@[expose] def zipPad (x : List Bool) : List Bool := interleave (splitDelim x).1 (splitDelim x).2

theorem zipPad_delimit_append (c d : List Bool) : zipPad (delimit c ++ d) = interleave c d := by
  simp [zipPad, splitDelim_delimit_append]

-- Labels of the component machine.
private inductive ZLabel | tag | bit | turn | zip | out | done
  deriving DecidableEq

private instance : Fintype ZLabel where
  elems := ⟨↑[ZLabel.tag, .bit, .turn, .zip, .out, .done], by decide⟩
  complete := fun x => by cases x <;> decide

-- The body of the zipping loop: pop a bit of each block (`false` when empty) and push both.
private def zipBody : TM2.Stmt (fun _ : Fin 4 => Bool) ZLabel Bool :=
  .pop 2 (fun _ o => o.getD false) <| .push 1 id <|
    .pop 0 (fun _ o => o.getD false) <| .push 1 id <| .goto fun _ => .zip

-- The component machine: stack 0 holds the input, stack 1 is scratch, stack 2 holds the first
-- block in order, stack 3 receives the output.
private def zProg : ZLabel → TM2.Stmt (fun _ : Fin 4 => Bool) ZLabel Bool
  | .tag => .peek 0 (fun _ o => o.isNone) <| .branch id (.goto fun _ => .turn)
      (.pop 0 (fun _ o => o.getD false) <|
        .branch id (.goto fun _ => .bit) (.goto fun _ => .turn))
  | .bit => .peek 0 (fun _ o => o.isNone) <| .branch id (.goto fun _ => .turn)
      (.pop 0 (fun _ o => o.getD false) <| .push 1 id <| .goto fun _ => .tag)
  | .turn => moveB 1 2 some id .turn .zip
  | .zip => .peek 2 (fun _ o => o.isNone) <|
      .branch id (.peek 0 (fun _ o => o.isNone) <| .branch id (.goto fun _ => .out) zipBody)
        zipBody
  | .out => moveB 1 3 some id .out .done
  | .done => .halt

-- Stack contents of the component machine.
private def zst (s0 s1 s2 s3 : List Bool) : Fin 4 → List Bool
  | 0 => s0
  | 1 => s1
  | 2 => s2
  | 3 => s3

private theorem zst_update0 (s0 s1 s2 s3 l : List Bool) :
    update (zst s0 s1 s2 s3) 0 l = zst l s1 s2 s3 := by
  funext k
  fin_cases k <;> rfl

private theorem zst_update1 (s0 s1 s2 s3 l : List Bool) :
    update (zst s0 s1 s2 s3) 1 l = zst s0 l s2 s3 := by
  funext k
  fin_cases k <;> rfl

private theorem zst_update2 (s0 s1 s2 s3 l : List Bool) :
    update (zst s0 s1 s2 s3) 2 l = zst s0 s1 l s3 := by
  funext k
  fin_cases k <;> rfl

private theorem read_run (s2 s3 : List Bool) : ∀ (x acc : List Bool) (v : Bool), ∃ v',
    RunLe zProg (x.length + 1) ⟨some .tag, v, zst x acc s2 s3⟩
      ⟨some .turn, v', zst (splitDelim x).2 ((splitDelim x).1.reverse ++ acc) s2 s3⟩
  | [], acc, v => ⟨true, Run.le (Run.single (by simp [zProg, zst, splitDelim])) (by simp)⟩
  | false :: r, acc, v => ⟨false, Run.le (Run.single (by
      simp [zProg, zst, splitDelim, zst_update0])) (by simp)⟩
  | [true], acc, v => by
    refine ⟨true, Run.le (Run.head (d := ⟨some ZLabel.bit, true, zst [] acc s2 s3⟩) ?_
      (Run.single ?_)) (by simp)⟩
    · simp [TM2.step, zProg, zst, zst_update0]
    · simp [zProg, zst, splitDelim]
  | true :: b :: r, acc, v => by
    obtain ⟨v', h⟩ := read_run s2 s3 r (b :: acc) b
    refine ⟨v', ?_⟩
    have h₁ : Run zProg 2 ⟨some .tag, v, zst (true :: b :: r) acc s2 s3⟩
        ⟨some .tag, b, zst r (b :: acc) s2 s3⟩ := by
      refine Run.head (d := ⟨some ZLabel.bit, true, zst (b :: r) acc s2 s3⟩) ?_ (Run.single ?_)
      · simp [TM2.step, zProg, zst, zst_update0]
      · simp [zProg, zst, zst_update0, zst_update1]
    have h₂ : RunLe zProg ((true :: b :: r).length + 1)
        ⟨some .tag, v, zst (true :: b :: r) acc s2 s3⟩
        ⟨some .turn, v', zst (splitDelim r).2 ((splitDelim r).1.reverse ++ b :: acc) s2 s3⟩ :=
      ((h₁.le le_rfl).trans h).mono (by simp; omega)
    simpa [splitDelim, List.reverse_cons, List.append_assoc] using h₂

private theorem zip_run (s3 : List Bool) : ∀ (n : ℕ) (c d acc : List Bool) (v : Bool),
    c.length + d.length ≤ n → ∃ v',
    RunLe zProg (c.length + d.length + 1) ⟨some .zip, v, zst d acc c s3⟩
      ⟨some .out, v', zst [] ((interleave c d).reverse ++ acc) [] s3⟩
  | _, [], [], acc, v, _ =>
    ⟨true, Run.le (Run.single (by simp [zProg, zst])) (by simp)⟩
  | 0, a :: c, d, acc, v, h => by simp at h
  | 0, [], b :: d, acc, v, h => by simp at h
  | n + 1, [], b :: d, acc, v, h => by
    have hn : ([] : List Bool).length + d.length ≤ n := by simp at h ⊢; omega
    obtain ⟨v', hr⟩ := zip_run s3 n [] d (b :: false :: acc) b hn
    refine ⟨v', ?_⟩
    have h₁ : Run zProg 1 ⟨some .zip, v, zst (b :: d) acc [] s3⟩
        ⟨some .zip, b, zst d (b :: false :: acc) [] s3⟩ :=
      Run.single (by simp [zProg, zipBody, zst, zst_update0, zst_update1, zst_update2])
    have h₂ : RunLe zProg (([] : List Bool).length + (b :: d).length + 1)
        ⟨some .zip, v, zst (b :: d) acc [] s3⟩
        ⟨some .out, v', zst [] ((interleave [] d).reverse ++ b :: false :: acc) [] s3⟩ :=
      ((h₁.le le_rfl).trans hr).mono (by simp; omega)
    simpa [interleave, List.reverse_cons, List.append_assoc] using h₂
  | n + 1, a :: c, [], acc, v, h => by
    have hn : c.length + ([] : List Bool).length ≤ n := by simp at h ⊢; omega
    obtain ⟨v', hr⟩ := zip_run s3 n c [] (false :: a :: acc) false hn
    refine ⟨v', ?_⟩
    have h₁ : Run zProg 1 ⟨some .zip, v, zst [] acc (a :: c) s3⟩
        ⟨some .zip, false, zst [] (false :: a :: acc) c s3⟩ :=
      Run.single (by simp [zProg, zipBody, zst, zst_update0, zst_update1, zst_update2])
    have h₂ : RunLe zProg ((a :: c).length + ([] : List Bool).length + 1)
        ⟨some .zip, v, zst [] acc (a :: c) s3⟩
        ⟨some .out, v', zst [] ((interleave c []).reverse ++ false :: a :: acc) [] s3⟩ :=
      ((h₁.le le_rfl).trans hr).mono (by simp; omega)
    simpa [interleave, List.reverse_cons, List.append_assoc] using h₂
  | n + 1, a :: c, b :: d, acc, v, h => by
    have hn : c.length + d.length ≤ n := by simp at h ⊢; omega
    obtain ⟨v', hr⟩ := zip_run s3 n c d (b :: a :: acc) b hn
    refine ⟨v', ?_⟩
    have h₁ : Run zProg 1 ⟨some .zip, v, zst (b :: d) acc (a :: c) s3⟩
        ⟨some .zip, b, zst d (b :: a :: acc) c s3⟩ :=
      Run.single (by simp [zProg, zipBody, zst, zst_update0, zst_update1, zst_update2])
    have h₂ : RunLe zProg ((a :: c).length + (b :: d).length + 1)
        ⟨some .zip, v, zst (b :: d) acc (a :: c) s3⟩
        ⟨some .out, v', zst [] ((interleave c d).reverse ++ b :: a :: acc) [] s3⟩ :=
      ((h₁.le le_rfl).trans hr).mono (by simp; omega)
    simpa [interleave, List.reverse_cons, List.append_assoc] using h₂

private theorem turn_run (s0 c : List Bool) (v : Bool) : ∃ v',
    Run zProg (c.length + 1) ⟨some .turn, v, zst s0 c.reverse [] []⟩
      ⟨some .zip, v', zst s0 [] c []⟩ := by
  obtain ⟨v', S', h, h1, h2, hk⟩ := moveB_run (M := zProg) (self := ZLabel.turn)
    (next := .zip) (a := (1 : Fin 4)) (b := 2) (d := some) (g := id) rfl (by decide) c.reverse
    c.reverse [] v (zst s0 c.reverse [] []) (by simp [zst]) rfl rfl
  refine ⟨v', ?_⟩
  have hS : S' = zst s0 [] c [] := by
    funext k
    fin_cases k
    · exact hk 0 (by decide) (by decide)
    · exact h1
    · simpa [zst] using h2
    · exact hk 3 (by decide) (by decide)
  simpa [hS] using h

private theorem out_run (s0 s2 r : List Bool) (v : Bool) : ∃ v' S',
    Run zProg (r.length + 1) ⟨some .out, v, zst s0 r.reverse s2 []⟩ ⟨some .done, v', S'⟩ ∧
      S' 3 = r := by
  obtain ⟨v', S', h, -, h3, -⟩ := moveB_run (M := zProg) (self := ZLabel.out)
    (next := .done) (a := (1 : Fin 4)) (b := 3) (d := some) (g := id) rfl (by decide) r.reverse
    r.reverse [] v (zst s0 r.reverse s2 []) (by simp [zst]) rfl rfl
  exact ⟨v', S', by simpa using h, by simpa [zst] using h3⟩

private theorem zProg_run (x : List Bool) : ∃ v S',
    RunLe zProg (6 * x.length + 4) ⟨some .tag, false, zst x [] [] []⟩
      ⟨some .done, v, S'⟩ ∧ S' 3 = zipPad x := by
  obtain ⟨v₁, h₁⟩ := read_run [] [] x [] false
  obtain ⟨v₂, h₂⟩ := turn_run (splitDelim x).2 (splitDelim x).1 v₁
  obtain ⟨v₃, h₃⟩ := zip_run [] _ (splitDelim x).1 (splitDelim x).2 [] v₂ le_rfl
  obtain ⟨v₄, S', h₄, h4⟩ := out_run [] [] (interleave (splitDelim x).1 (splitDelim x).2) v₃
  refine ⟨v₄, S', ?_, h4⟩
  have hc := length_splitDelim_le x
  have hl := length_interleave (splitDelim x).1 (splitDelim x).2
  simp only [List.append_nil] at h₁ h₃
  exact (((h₁.trans (h₂.le le_rfl)).trans h₃).trans (h₄.le le_rfl)).mono (by
    rw [hl]; have := max_le_add_of_nonneg (Nat.zero_le (splitDelim x).1.length)
      (Nat.zero_le (splitDelim x).2.length); omega)

private def zComp : Host.Comp where
  K := Fin 4
  Γ := fun _ => Bool
  L := ZLabel
  prog := zProg
  ks := [0, 1, 2, 3]
  ks_nodup := by decide
  mem_ks := by decide

/- **Raw interleaving is polynomial-time.** -/
theorem isPolyTime_zipPad : IsPolyTime zipPad := by
  refine Host.isPolyTime_reduction (c := zComp) (cX := (0 : Fin 4)) (cO := (3 : Fin 4))
    (gX := id) (start := ZLabel.tag) (done := ZLabel.done) (Equiv.refl Bool) zipPad
    (Polynomial.C 6 * Polynomial.X + Polynomial.C 4) rfl ?_
  intro x
  obtain ⟨v, S', h, hS⟩ := zProg_run x
  refine ⟨v, S', ?_, hS.trans (List.map_id _).symm⟩
  have hi : update (fun _ : Fin 4 => ([] : List Bool)) 0 (x.map id) = zst x [] [] [] := by
    funext k
    fin_cases k <;> simp [zst]
  change RunLe zProg ((Polynomial.C 6 * Polynomial.X + Polynomial.C 4).eval x.length)
    ⟨some .tag, false, update (fun _ : Fin 4 => ([] : List Bool)) 0 (x.map id)⟩
    ⟨some .done, v, S'⟩
  rw [hi]
  exact h.mono (by simp)

end Cslib.Complexity.PolynomialEncoding.ZipPad

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import MathlibExt.Computability.Complexity
import CSLibExt.Computability.Complexity.Host
import CSLibExt.Computability.Complexity.FramedCNF.Block
import CSLibExt.Computability.Complexity.Karp.BinaryCspVerify
import MathlibExt.Computability.BinaryNatEncoding
import Mathlib.Tactic.FinCases

/-!
# The clamped unary of a framed number

A bit string that starts with a delimited frame, with payload $p$, followed by a rest $r$ is sent
to $\min(n, |r|)$ copies of false followed by true; any other bit string is sent to the single bit
true (`clampedUnary`). Here $n$ is the number that Mathlib's `Computability.decodeNat` reads from
$p$: its binary digits, least significant first, are the bits of $p$, writing $1$ for true and $0$
for false, followed by a final $1$ when $p$ is nonempty and ends in false, and the empty payload
gives $n = 0$. Read as a binary number, least significant bit first, the output is
$2^{\min(n, |r|)}$; its run of falses is $\min(n, |r|)$ in unary. Both readings are computable in
polynomial time (`isPolyTime_clampedUnary`): the rest $r$ bounds the number of decrements of the
binary counter, so a large $n$ costs no more than $|r|$ of them.

The machine reads the frame with the framed block reader, normalizes the payload to the canonical
binary encoding of $n$, and then, while the rest and the counter are both nonempty, pops one bit
of the rest, pushes false onto the output and decrements the counter.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.FramedCNF

/-- **Clamped unary of a framed number.** Let $x$ be a bit string. If $x$ is a delimited frame with
payload $p$ followed by a rest $r$, let $n$ be the natural number whose binary digits, least
significant first, are the bits of $p$, writing $1$ for true and $0$ for false, followed by a final
$1$ when $p$ is nonempty and ends in false, with $n = 0$ for the empty payload (Mathlib's
`Computability.decodeNat`). The output is $\min(n, |r|)$ copies of false followed by a single true,
where $|r|$ is the length of $r$. Otherwise the output is the single bit true.

Source: introduced here; it was the private `Clip` machine of the CUT COVER membership proof
(`CutCoverCutCoverMemNP.lean`). -/
def clampedUnary (x : List Bool) : List Bool :=
  match undelimit x with
  | none => [true]
  | some (p, r) => List.replicate (min (Computability.decodeNat p) r.length) false ++ [true]

end Cslib.Complexity.PolynomialEncoding

namespace Cslib.Complexity.PolynomialEncoding.ClampedUnary

open Turing Function MetaMathlibExt.TM2Program
open MetaMathlibExt.BitstringEncoding Cslib.Complexity.FramedCNF

private def st (x r n a o : List Bool) : Fin 5 → List Bool
  | 0 => x
  | 1 => r
  | 2 => n
  | 3 => a
  | _ => o

private def prog : Fin 9 → TM2.Stmt (fun _ : Fin 5 => Bool) (Fin 9) Bool
  | 0 => .push 4 (fun _ => true) (.goto fun _ => 1)
  | 1 => Cslib.Complexity.FramedCNF.Block.read 0 1 some id 1 2 8
  | 2 => .peek 1 (fun _ o => decide (o = some false)) <| .branch id
      (.push 1 (fun _ => true) (.goto fun _ => 3)) (.goto fun _ => 3)
  | 3 => moveB 1 2 some id 3 4
  | 4 => .peek 0 (fun _ o => o.isSome) <| .branch id
      (.peek 2 (fun _ o => o.isSome) <| .branch id
        (.pop 0 (fun s _ => s) <| .push 4 (fun _ => false) (.goto fun _ => 5))
        (.goto fun _ => 8)) (.goto fun _ => 8)
  | 5 => .pop 2 (fun _ o => o.getD true) <| .branch id
      (.goto fun _ => 6) (.push 3 (fun _ => true) (.goto fun _ => 5))
  | 6 => .peek 2 (fun _ o => o.isSome) <| .branch id
      (.push 2 (fun _ => false) (.goto fun _ => 7)) (.goto fun _ => 7)
  | 7 => moveB 3 2 some id 7 4
  | _ => .halt

private theorem update_st (x r n a o z : List Bool) (k : Fin 5) :
    update (st x r n a o) k z =
      st (if k = 0 then z else x) (if k = 1 then z else r)
        (if k = 2 then z else n) (if k = 3 then z else a)
        (if k = 4 then z else o) := by
  funext j
  fin_cases k <;> fin_cases j <;> rfl

private theorem restore (x p a o : List Bool) (v : Bool) :
    ∃ v', Run prog (a.length + 1) ⟨some 7, v, st x [] p a o⟩
      ⟨some 4, v', st x [] (a.reverse ++ p) [] o⟩ := by
  obtain ⟨v', S, hr, ha, hn, hk⟩ := moveB_run (M := prog) (self := 7) (next := 4)
    (a := (3 : Fin 5)) (b := 2) (d := some) (g := id) rfl (by decide)
    a a [] v (st x [] p a o) (by simp [st]) rfl rfl
  have he : S = st x [] (a.reverse ++ p) [] o := by
    funext k
    fin_cases k
    · exact hk 0 (by decide) (by decide)
    · exact hk 1 (by decide) (by decide)
    · simpa [st] using hn
    · exact ha
    · exact hk 4 (by decide) (by decide)
  exact ⟨v', he ▸ hr⟩

private theorem decrement (p a x o : List Bool) (v : Bool) :
    ∃ v', RunLe prog (2 * p.length + a.length + 3)
      ⟨some 5, v, st x [] p a o⟩
      ⟨some 4, v', st x [] (a.reverse ++ Cslib.Complexity.Karp.CspVerify.decBits p) [] o⟩ := by
  induction p generalizing a v with
  | nil =>
    have hs : Run prog 1 ⟨some 5, v, st x [] [] a o⟩
        ⟨some 6, true, st x [] [] a o⟩ := by
      apply Run.single
      simp [prog, TM2.stepAux, st, update_st]
    have ht : Run prog 1 ⟨some 6, true, st x [] [] a o⟩
        ⟨some 7, false, st x [] [] a o⟩ := by
      apply Run.single
      simp [prog, TM2.stepAux, st]
    obtain ⟨v', hr⟩ := restore x [] a o false
    exact ⟨v', ((hs.trans ht).trans hr).le (by simp; omega)⟩
  | cons b p ih =>
    cases b with
    | false =>
      obtain ⟨v', hr⟩ := ih (true :: a) false
      have hs : Run prog 1 ⟨some 5, v, st x [] (false :: p) a o⟩
          ⟨some 5, false, st x [] p (true :: a) o⟩ := by
        apply Run.single
        simp [prog, TM2.stepAux, st, update_st]
      refine ⟨v', ?_⟩
      simpa [Cslib.Complexity.Karp.CspVerify.decBits, List.reverse_cons,
        List.append_assoc] using ((hs.le le_rfl).trans hr).mono (by simp; omega)
    | true =>
      let q := if p = [] then [] else false :: p
      have hs : Run prog 1 ⟨some 5, v, st x [] (true :: p) a o⟩
          ⟨some 6, true, st x [] p a o⟩ := by
        apply Run.single
        simp [prog, TM2.stepAux, st, update_st]
      have ht : Run prog 1 ⟨some 6, true, st x [] p a o⟩
          ⟨some 7, p.isEmpty.not, st x [] q a o⟩ := by
        apply Run.single
        cases p <;> simp [prog, TM2.stepAux, st, q, update_st]
      obtain ⟨v', hr⟩ := restore x q a o p.isEmpty.not
      refine ⟨v', ?_⟩
      simpa [q, Cslib.Complexity.Karp.CspVerify.decBits] using
        (((hs.trans ht).trans hr).le (by simp; omega))

private theorem loop (x : List Bool) (n B : ℕ)
    (hb : (Computability.encodeNat n).length ≤ B) (o : List Bool) (v : Bool) :
    ∃ v', RunLe prog (x.length * (2 * B + 5) + 1)
      ⟨some 4, v, st x [] (Computability.encodeNat n) [] o⟩
      ⟨some 8, v', st (x.drop n) [] (Computability.encodeNat (n - x.length)) []
        (List.replicate (min n x.length) false ++ o)⟩ := by
  induction x generalizing n o v with
  | nil =>
    refine ⟨false, (Run.single ?_).le (by simp)⟩
    simp [prog, TM2.stepAux, st]
  | cons b x ih =>
    cases n with
    | zero =>
      refine ⟨false, (Run.single ?_).le (by simp)⟩
      simp [prog, TM2.stepAux, st, Computability.encodeNat, Computability.encodeNum]
    | succ n =>
      have hn : Computability.encodeNat (n + 1) ≠ [] := by
        intro h
        have hz : n + 1 = 0 := by
          have hd0 : Computability.decodeNat [] = 0 := rfl
          simpa only [Computability.decode_encodeNat, hd0] using
            congrArg Computability.decodeNat h
        omega
      have hs : Run prog 1
          ⟨some 4, v, st (b :: x) [] (Computability.encodeNat (n + 1)) [] o⟩
          ⟨some 5, true, st x [] (Computability.encodeNat (n + 1)) [] (false :: o)⟩ := by
        apply Run.single
        cases hp : Computability.encodeNat (n + 1) with
        | nil => exact (hn hp).elim
        | cons c p => simp [prog, TM2.stepAux, st, update_st]
      obtain ⟨v₁, hd⟩ := decrement (Computability.encodeNat (n + 1)) [] x (false :: o) true
      simp only [List.reverse_nil, List.nil_append,
        Cslib.Complexity.Karp.CspVerify.decBits_encodeNat] at hd
      have hb' : (Computability.encodeNat n).length ≤ B := by
        rw [MetaMathlibExt.BinaryNatEncoding.length_encodeNat]
        exact (Nat.size_le_size (Nat.le_succ n)).trans
          (by simpa using hb)
      obtain ⟨v', hr⟩ := ih n hb' (false :: o) v₁
      refine ⟨v', ?_⟩
      have he : List.replicate (min n x.length) false ++ false :: o =
          List.replicate (min (n + 1) (x.length + 1)) false ++ o := by
        rw [min_add_add_right, List.replicate_add]
        simp [List.append_assoc]
      rw [he] at hr
      have ht := ((hs.le le_rfl).trans hd).trans hr
      simpa only [List.drop_succ_cons, List.length_cons, Nat.add_sub_add_right] using
        ht.mono (by simp only [List.length_nil]; nlinarith)

private theorem read_bad (x : List Bool) (hx : undelimit x = none) :
    ∃ v S, RunLe prog (x.length + 1)
      ⟨some 1, false, st x [] [] [] [true]⟩ ⟨some 8, v, S⟩ ∧ S 4 = [true] := by
  let M : Fin 3 → TM2.Stmt (fun _ : Fin 2 => Bool) (Fin 3) Bool
    | 0 => Cslib.Complexity.FramedCNF.Block.read 0 1 some id 0 1 2
    | _ => .halt
  let E : MetaMathlibExt.TM2Embedding.SEmb (fun _ : Fin 2 => Bool)
      (fun _ : Fin 5 => Bool) := {
    e := fun k => k.castLE (by decide)
    inj := by intro a b h; exact Fin.ext (congrArg (fun k : Fin 5 => k.val) h)
    ι := fun _ => Equiv.refl Bool }
  let φ : Fin 3 → Fin 9 | 0 => 1 | 1 => 2 | _ => 8
  have he : MetaMathlibExt.TM2Embedding.Embeds E φ M prog := by
    intro l
    fin_cases l
    · left
      simp [prog, φ, M, E, MetaMathlibExt.TM2Embedding.mapS,
        Cslib.Complexity.FramedCNF.Block.read, isBit, bitOf]; rfl
    · right
      rfl
    · right
      rfl
  let S₀ : Fin 2 → List Bool := fun k => if k = 0 then x else []
  obtain ⟨v, S, hr⟩ := Cslib.Complexity.FramedCNF.Block.run_none (M := M)
    (a := 0) (b := 1) (self := 0) (good := 1) (bad := 2)
    (d := some) (g := id) rfl (by decide) id (fun _ => rfl) x false S₀ (by simp [S₀]) hx
  have ha : MetaMathlibExt.TM2Embedding.Agree E S₀ (st x [] [] [] [true]) := by
    intro k
    fin_cases k <;> simp [E, S₀, st]
  obtain ⟨S', hr', -, hf⟩ := MetaMathlibExt.TM2Embedding.runLe_embed φ he hr ha
  refine ⟨v, S', hr', ?_⟩
  exact hf 4 (by intro k; fin_cases k <;> decide)

private theorem read_good (p r : List Bool) :
    ∃ v S, RunLe prog (10 * ((delimit p ++ r).length + 1) ^ 2)
      ⟨some 1, false, st (delimit p ++ r) [] [] [] [true]⟩
      ⟨some 8, v, S⟩ ∧
      S 4 = List.replicate (min (Computability.decodeNat p) r.length) false ++ [true] := by
  obtain ⟨S, hread, hx, hp, hk⟩ := Cslib.Complexity.FramedCNF.Block.run_delimit
    (M := prog) (a := 0) (b := 1) (self := 1) (good := 2) (bad := 8)
    (d := some) (g := id) rfl (by decide) id (fun _ => rfl) p r false
    (st (delimit p ++ r) [] [] [] [true]) (by simp [st])
  have he : S = st r p.reverse [] [] [true] := by
    funext k
    fin_cases k
    · exact hx
    · simpa [st] using hp
    · exact hk 2 (by decide) (by decide)
    · exact hk 3 (by decide) (by decide)
    · exact hk 4 (by decide) (by decide)
  rw [he] at hread
  have hn : Run prog 1 ⟨some 2, false, st r p.reverse [] [] [true]⟩
      ⟨some 3, decide (p.getLast? = some false),
        st r (normalizeNat p).reverse [] [] [true]⟩ := by
    apply Run.single
    rw [List.getLast?_eq_head?_reverse]
    cases h : p.reverse.head? <;>
      simp only [prog, Fin.isValue, TM2.stepAux, st, h, reduceCtorEq, decide_false,
        Option.some.injEq, Bool.decide_eq_false, id_eq, update_st, ↓reduceIte,
        Fin.reduceEq, cond_eq_ite, Bool.false_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
        normalizeNat, List.getLast?_eq_head?_reverse]
    rename_i b
    cases b <;> simp [List.reverse_append]
  obtain ⟨v, S', hmove, h1, h2, hkeep⟩ := moveB_run (M := prog)
    (self := 3) (next := 4) (a := (1 : Fin 5)) (b := 2) (d := some) (g := id)
    rfl (by decide) (normalizeNat p).reverse (normalizeNat p).reverse []
    (decide (p.getLast? = some false))
    (st r (normalizeNat p).reverse [] [] [true]) (by simp [st]) rfl rfl
  have hm : S' = st r [] (Computability.encodeNat (Computability.decodeNat p)) [] [true] := by
    funext k
    fin_cases k
    · exact hkeep 0 (by decide) (by decide)
    · exact h1
    · simpa [st, normalizeNat_eq_encode_decode] using h2
    · exact hkeep 3 (by decide) (by decide)
    · exact hkeep 4 (by decide) (by decide)
  rw [hm] at hmove
  have hb : (Computability.encodeNat (Computability.decodeNat p)).length ≤ p.length + 1 := by
    rw [← normalizeNat_eq_encode_decode]
    exact length_normalizeNat_le p
  obtain ⟨v', hloop⟩ := loop r (Computability.decodeNat p) (p.length + 1) hb [true] v
  refine ⟨v', st (r.drop (Computability.decodeNat p)) []
    (Computability.encodeNat (Computability.decodeNat p - r.length)) []
    (List.replicate (min (Computability.decodeNat p) r.length) false ++ [true]), ?_, rfl⟩
  have ht := (((hread.trans hn).trans hmove).le le_rfl).trans hloop
  exact ht.mono (by
    have hl := length_normalizeNat_le p
    simp only [List.length_append, length_delimit, List.length_reverse]
    nlinarith)

end Cslib.Complexity.PolynomialEncoding.ClampedUnary

namespace Cslib.Complexity.PolynomialEncoding

open Turing Function MetaMathlibExt.TM2Program
open MetaMathlibExt.BitstringEncoding Cslib.Complexity.FramedCNF
open ClampedUnary

/-- **The clamped unary is computable in polynomial time.** The function `clampedUnary`, which
sends a bit string made of a delimited frame with payload $p$ and a rest $r$ to $\min(n, |r|)$
copies of false followed by true, and any other bit string to the single bit true, is computable
in polynomial time for the canonical bit-string encodings. Here $n$ is the number that
`Computability.decodeNat` reads from $p$: its binary digits, least significant first, are the bits
of $p$, writing $1$ for true and $0$ for false, followed by a final $1$ when $p$ is nonempty and
ends in false, and the empty payload gives $n = 0$.

Source: derived here; the machine and its proof were the private `Clip` machine of the CUT COVER
membership proof (`CutCoverCutCoverMemNP.lean`). -/
theorem isPolyTime_clampedUnary : MetaMathlibExt.ComplexityTheory.IsPolyTime clampedUnary := by
  let c : Cslib.Complexity.Host.Comp := {
    K := Fin 5, Γ := fun _ => Bool, L := Fin 9, prog := prog,
    ks := [0, 1, 2, 3, 4], ks_nodup := by decide, mem_ks := by decide }
  apply Cslib.Complexity.Host.isPolyTime_reduction (c := c)
    (cX := 0) (cO := 4) (gX := id) (start := 0) (done := 8)
    (Equiv.refl Bool) clampedUnary (Polynomial.C 11 * (Polynomial.X + 1) ^ 2) rfl
  intro x
  have hi : update (fun _ : Fin 5 => ([] : List Bool)) 0 (x.map id) = st x [] [] [] [] := by
    funext k
    fin_cases k <;> simp [st]
  have hs : Run prog 1 ⟨some 0, false, st x [] [] [] []⟩
      ⟨some 1, false, st x [] [] [] [true]⟩ := by
    apply Run.single
    simp [prog, TM2.stepAux, st, update_st]
  rw [hi]
  cases hx : undelimit x with
  | none =>
    obtain ⟨v, S, hr, ho⟩ := read_bad x hx
    refine ⟨v, S, ((hs.le le_rfl).trans hr).mono (by
      simp
      nlinarith [pow_pos (show 0 < x.length + 1 by omega) 2]), ?_⟩
    simpa [c, clampedUnary, hx] using ho
  | some pr =>
    obtain ⟨p, r⟩ := pr
    have he := (Cslib.CookLevin.undelimit_eq_some_iff x p r).mp hx
    obtain ⟨v, S, hr, ho⟩ := read_good p r
    rw [← he] at hr
    refine ⟨v, S, ((hs.le le_rfl).trans hr).mono (by
      simp
      nlinarith [pow_pos (show 0 < x.length + 1 by omega) 2]), ?_⟩
    simpa [c, clampedUnary, hx] using ho

end Cslib.Complexity.PolynomialEncoding

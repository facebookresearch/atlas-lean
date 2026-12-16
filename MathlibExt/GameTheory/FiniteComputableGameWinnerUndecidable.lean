/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.FiniteComputableGame
public import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Halting

/-!
# Undecidability of deciding the winner of a finite game

No program decides, given the number of moves and a program for the winning function, whether
player I has a winning strategy in a finite game of perfect information with natural-number
moves. The proof reduces the halting problem to one-move games: player I wins the game attached
to a code `c` exactly when `c` halts on input `0`, since a winning first move is one whose code
is a step bound at which the bounded evaluator `Code.evaln` succeeds. The main result is
`no_partial_decider_firstWins`; all helpers are private.

## References

* B. Poonen, *Undecidable problems: a sampler*, in *Interpreting Gödel: Critical Essays*,
  Cambridge University Press, 2014, pp. 211–241,
  [arXiv:1204.0299v2](https://arxiv.org/abs/1204.0299v2), Theorem 14.1 and §14.1.
-/

set_option autoImplicit false

namespace MathlibExt.GameTheory

open Encodable Nat.Partrec

/-- Bounded halting test: `true` iff `c` halts on input `0` within `k` steps. -/
private def haltBound (p : Code × ℕ) : Bool :=
  (Code.evaln p.2 p.1 0).isSome

private theorem haltBound_primrec : Primrec haltBound := by
  have h1 : Primrec (fun p : Code × ℕ => ((p.2, p.1), 0)) :=
    (Primrec.snd.pair Primrec.fst).pair (Primrec.const 0)
  have h2 := Code.primrec_evaln.comp h1
  exact (Primrec.option_isSome.comp h2).of_eq fun p => rfl

private theorem haltBound_computable : Computable haltBound :=
  haltBound_primrec.to_comp

/-- Every computable function is computed by a code. -/
private theorem exists_code_of_computable {α σ : Type*} [Primcodable α] [Primcodable σ]
    {f : α → σ} (hf : Computable f) :
    ∃ c : Code, ∀ a, c.eval (encode a) = Part.some (encode (f a)) := by
  obtain ⟨c, hc⟩ := Code.exists_code.1 hf
  exact ⟨c, fun a => by simp [hc, encodek, PFun.coe_val]⟩

private noncomputable def haltCode : Code :=
  Classical.choose (exists_code_of_computable haltBound_computable)

private theorem haltCode_spec (p : Code × ℕ) :
    haltCode.eval (encode p) = Part.some (encode (haltBound p)) :=
  Classical.choose_spec (exists_code_of_computable haltBound_computable) p

private theorem finEquivSubtype_val_zero : (Fin.equivSubtype (0 : Fin 1)).val = 0 := rfl

private theorem piEquiv_val_eq (x : Fin 1 → ℕ) :
    ((Equiv.piEquivSubtypeSigma (Fin 1) (fun _ => ℕ)) x).val =
      fun i : Fin 1 => (⟨i, x i⟩ : Σ _ : Fin 1, ℕ) := rfl

private theorem vectorEquiv_symm_eq (s : Fin 1 → Σ _ : Fin 1, ℕ) :
    (Equiv.vectorEquivFin _ _).symm s = List.Vector.ofFn s := rfl

private theorem vectorOfFn_val_eq (s : Fin 1 → Σ _ : Fin 1, ℕ) :
    (List.Vector.ofFn s).val = List.ofFn s := rfl

private theorem vector_encode_eq (v : List.Vector (Σ _ : Fin 1, ℕ) 1) :
    encode v = encode v.val := by
  cases v
  rfl

/-- The standard encoding of a one-move play, as explicit pairing arithmetic in its move. -/
private theorem finPi_encode_eq (x : Fin 1 → ℕ) :
    encode x = Nat.succ (Nat.pair (Nat.pair 0 (x 0)) 0) := by
  simp only [Encodable.encode_ofEquiv, Subtype.encode_eq, piEquiv_val_eq,
    vectorEquiv_symm_eq, vector_encode_eq, vectorOfFn_val_eq, List.ofFn_succ, List.ofFn_zero,
    Encodable.encode_list_cons, Encodable.encode_list_nil, Encodable.encode_sigma_val,
    finEquivSubtype_val_zero, Encodable.encode_nat]

private theorem finPiEncode_primrec :
    Primrec (fun x : Fin 1 → ℕ => Nat.succ (Nat.pair (Nat.pair 0 (x 0)) 0)) := by
  have happ : Primrec (fun x : Fin 1 → ℕ => x 0) :=
    Primrec.fin_app.comp Primrec.id (Primrec.const 0)
  have hmid : Primrec (fun x : Fin 1 → ℕ => Nat.pair 0 (x 0)) :=
    Primrec₂.natPair.comp (Primrec.const 0) happ
  have houter : Primrec (fun x : Fin 1 → ℕ => Nat.pair (Nat.pair 0 (x 0)) 0) :=
    Primrec₂.natPair.comp hmid (Primrec.const 0)
  exact Primrec.succ.comp houter

/-- The standard encoding of one-move plays is computable. -/
private theorem finPiEncode_computable : Computable (fun x : Fin 1 → ℕ => encode x) :=
  finPiEncode_primrec.to_comp.of_eq fun x => (finPi_encode_eq x).symm

/-- A code's number is at least the move it encodes. -/
private theorem encode_ge_apply (x : Fin 1 → ℕ) : x 0 ≤ encode x := by
  rw [finPi_encode_eq]
  exact (Nat.right_le_pair 0 (x 0)).trans
    ((Nat.left_le_pair _ 0).trans (Nat.le_succ _))

private theorem winnerFun_computable (c : Code) :
    Computable (fun x : Fin 1 → ℕ => haltBound (c, encode x)) :=
  haltBound_computable.comp ((Computable.const c).pair finPiEncode_computable)

/-- The one-move game attached to a code: player I wins with a move whose code bounds the
halting time of `c` on input `0`. -/
private def gameOf (c : Code) : FiniteComputableGame where
  moves := 1
  moves_pos := by decide
  winner := fun x => haltBound (c, encode x)
  winner_computable := winnerFun_computable c

/-- A code computing the winning function of `gameOf c`, from the code for `haltBound`. -/
private noncomputable def winnerCode (c : Code) : Code :=
  haltCode.curry (encode c)

private theorem winnerCode_spec (c : Code) (x : Fin (gameOf c).moves → ℕ) :
    (winnerCode c).eval (encode x) = Part.some (encode ((gameOf c).winner x)) := by
  have h1 := haltCode_spec (c, encode x)
  change (haltCode.curry (encode c)).eval (encode x) = _
  rw [Code.eval_curry]
  change haltCode.eval (encode (c, encode x)) = _
  exact h1

/-- In a one-move game, player I has a winning strategy iff some move wins. -/
private theorem firstWins_oneMove (G : FiniteComputableGame) (h : G.moves = 1) :
    G.FirstWins ↔ ∃ x : Fin G.moves → ℕ, G.winner x = true := by
  constructor
  · rintro ⟨σ, hσ⟩
    have hfollow : G.FollowsBefore 0 σ (fun _ => σ []) := by
      intro n hn hk
      have hn0 : n = 0 := by omega
      subst hn0
      have hh : MathlibExt.SetTheory.Determinacy.history (fun _ => σ []) 0 = [] :=
        List.length_eq_zero_iff.mp (MathlibExt.SetTheory.Determinacy.length_history _ _)
      rw [hh]
    exact ⟨fun _ => σ [], hσ _ hfollow⟩
  · rintro ⟨x, hx⟩
    have hpos : 0 < G.moves := by omega
    refine ⟨fun _ => x ⟨0, hpos⟩, fun s hs => ?_⟩
    have hs0 : s 0 = x ⟨0, hpos⟩ := hs 0 (by omega) rfl
    have hfun : (fun i : Fin G.moves => s i.val) = x := by
      funext i
      have hi0 : i.val = 0 := by
        have hi := i.isLt
        omega
      calc s i.val = s 0 := by rw [hi0]
        _ = x ⟨0, hpos⟩ := hs0
        _ = x i := by congr 1; exact Fin.ext hi0.symm
    change G.winner (fun i : Fin G.moves => s i.val) = true
    rw [hfun]
    exact hx

private theorem evaln_isSome_mono {c : Code} {k₀ k : ℕ} (hle : k₀ ≤ k)
    (h : (Code.evaln k₀ c 0).isSome = true) : (Code.evaln k c 0).isSome = true := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp h
  have hmem : y ∈ Code.evaln k c 0 := Code.evaln_mono hle (Option.mem_def.mpr hy)
  exact Option.isSome_iff_exists.mpr ⟨y, Option.mem_def.mp hmem⟩

/-- Player I wins `gameOf c` iff `c` halts on input `0`. -/
private theorem firstWins_gameOf (c : Code) :
    (gameOf c).FirstWins ↔ (c.eval 0).Dom := by
  rw [firstWins_oneMove _ rfl]
  constructor
  · rintro ⟨x, hx⟩
    have hx' : (Code.evaln (encode x) c 0).isSome = true := hx
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hx'
    exact Part.dom_iff_mem.mpr ⟨y, Code.evaln_sound (Option.mem_def.mpr hy)⟩
  · intro hdom
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hdom
    obtain ⟨k₀, hk₀⟩ := Code.evaln_complete.mp hy
    refine ⟨fun _ => k₀, ?_⟩
    have hle : k₀ ≤ encode (fun _ : Fin 1 => k₀) :=
      encode_ge_apply (fun _ : Fin 1 => k₀)
    have hk₀' : (Code.evaln k₀ c 0).isSome = true :=
      Option.isSome_iff_exists.mpr ⟨y, Option.mem_def.mp hk₀⟩
    have hk' : (Code.evaln (encode (fun _ : Fin 1 => k₀)) c 0).isSome = true :=
      evaln_isSome_mono hle hk₀'
    exact hk'

/-- No algorithm decides whether player I has a winning strategy in a finite game of perfect
information with alternating natural-number moves, given its positive move count and a program
computing its total Boolean winning function. No partial program `d`, given the encoding of every
such description `(G.moves, c)`, halts with the encoding of a Boolean that is `true` exactly when
`FirstWins` holds; nothing is required of `d` on other inputs, where it may diverge. The program
`c` takes the standard encoding of the finite move vector and returns the encoding of the winning
Boolean (`true` for player I). There is no requirement to decide whether a program computes a
total winning function.

Source: B. Poonen, *Undecidable problems: a sampler*, in *Interpreting Gödel: Critical Essays*,
Cambridge University Press, 2014, pp. 211–241, arXiv:1204.0299v2, Theorem 14.1 and §14.1.
The source's reduction already uses one-move games. -/
public theorem no_partial_decider_firstWins :
    ¬ ∃ d : Code, ∀ (G : FiniteComputableGame) (c : Code),
      (∀ x : Fin G.moves → ℕ, c.eval (encode x) = Part.some (encode (G.winner x))) →
      ∃ b : Bool, d.eval (encode (G.moves, c)) = Part.some (encode b) ∧ (b = true ↔ G.FirstWins)
    := by
  classical
  rintro ⟨d, hd⟩
  have hwc : Computable (fun c : Code => winnerCode c) :=
    (Primrec₂.to_comp Code.primrec₂_curry).comp (Computable.const _) Computable.encode
  have hg : Computable (fun c : Code => encode (1, winnerCode c)) :=
    Computable.encode.comp ((Computable.const 1).pair hwc)
  have hdec : Computable (fun o : Option Bool => decide (o = some true)) :=
    (Primrec.eq.comp Primrec.id (Primrec.const (some true))).decide.to_comp
  have hinner :
      Computable₂ (fun (_ : Code) (y : ℕ) => decide (decode (α := Bool) y = some true)) :=
    (hdec.comp Computable.decode).comp Computable.snd
  have hF : Partrec (fun c : Code => (d.eval (encode (1, winnerCode c))).map
      (fun y => decide (decode (α := Bool) y = some true))) :=
    (Code.eval_part.comp (Computable.const d) hg).map hinner
  have hcomp : Computable (fun c : Code => decide ((c.eval 0).Dom)) := by
    refine hF.of_eq_tot fun c => ?_
    obtain ⟨b, hdb, hb⟩ := hd (gameOf c) (winnerCode c) (winnerCode_spec c)
    have hiff : (c.eval 0).Dom ↔ b = true := (firstWins_gameOf c).symm.trans hb.symm
    have hdb' : d.eval (encode (1, winnerCode c)) = Part.some (encode b) := hdb
    change decide ((c.eval 0).Dom) ∈ (d.eval (encode (1, winnerCode c))).map _
    rw [hdb', Part.map_some, Part.mem_some_iff]
    cases b with
    | true =>
      have hdom : (c.eval 0).Dom := hiff.mpr rfl
      simp [hdom]
    | false =>
      have hnd : ¬ (c.eval 0).Dom := fun h => absurd (hiff.mp h) (by decide)
      simp [hnd]
  exact ComputablePred.halting_problem 0 (Computable.computablePred hcomp)

end MathlibExt.GameTheory

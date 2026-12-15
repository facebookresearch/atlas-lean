/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.Sat3FramedInput
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackProgramHost
import Mathlib.Data.Fintype.Option

/-!
# Running a stack program after verified 3SAT framing

The width emitter writes either the success marker and canonical formula, or an empty word.
A downstream program is verified only on these guaranteed stores. The two machines run in
sequence on typed, distinct stacks in one `TokThen` emitter. This does not assume the downstream
program works on arbitrary truncated marked data, since the tokenizer cannot produce that data.
-/

@[expose] public section

namespace Cslib.Complexity.Karp.Sat3Then

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open Cslib.Logic.LegacyPL Cslib.Complexity.SatVerifier Cslib.Complexity.PolynomialEncoding
open SatTokenWords

variable {K A : Type} [DecidableEq K]

/-- One token stack and the Boolean stacks of the downstream program. -/
@[reducible] def Alphabet (K : Type) : Option K → Type
  | none => Sym
  | some _ => Bool

/-- The width emitter's token stack and its output, which is the next stage's input. -/
def widthEmbedding (input : K) : SEmb SatTokenWords.Alphabet (Alphabet K) where
  e k := if k then some input else none
  inj a b h := by cases a <;> cases b <;> simp_all
  ι k := by cases k <;> exact Equiv.refl _

/-- The all-bit program runs on the downstream stacks, leaving the token stack alone. -/
def downstreamEmbedding (K : Type) : SEmb (fun _ : K => Bool) (Alphabet K) where
  e := some
  inj _ _ := Option.some.inj
  ι _ := Equiv.refl Bool

/-- The label space of the width scan followed by a closed stack program. -/
abbrev Label (p : StackProgram.Code (fun _ : K => Bool) A) := WidthLabel ⊕ (p.Lab ⊕ Unit)

/-- The framing exit is the first label of the downstream program, not a halt. -/
def widthLabels (p : StackProgram.Code (fun _ : K => Bool) A) : WidthLabel → Label p := fun l =>
  if l = .inr 2 then .inr (.inl p.start) else .inl l

/-- The two machine segments share exactly the framed-data stack. -/
def prog (p : StackProgram.Code (fun _ : K => Bool) A) (input : K) :
    Label p → TM2.Stmt (Alphabet K) (Label p) Bool
  | .inl l => mapS (widthEmbedding input) (widthLabels p) (widthProg l)
  | .inr l => mapS (downstreamEmbedding K) Sum.inr (StackProgram.close p l)

omit [DecidableEq K] in
private theorem embedsWidth (p : StackProgram.Code (fun _ : K => Bool) A) (input : K) :
    Embeds (widthEmbedding input) (widthLabels p) widthProg (prog p input) := by
  intro l
  by_cases h : l = .inr 2
  · subst l; exact Or.inr rfl
  · exact Or.inl (by rw [widthLabels, ite_eq_right h]; rfl)

/-- Compile together the 3SAT framing and the downstream bit machine. The hypothesis is a
bounded actual run for every framed formula (including the empty width-rejection word). -/
@[reducible] noncomputable def emitter (p : StackProgram.Code (fun _ : K => Bool) A) (input out : K)
    (g : CNF → List Bool) (B : ℕ → ℕ) (hb : Monotone B)
    (hrun : ∀ φ : CNF, p.Runs (B (toks φ).length)
      (update (fun _ => []) input (widthOut φ)) (fun _ S => S out = g φ)) : Emitter where
  K := Option K
  Γ := Alphabet K
  L := Label p
  decL := Classical.decEq _
  prog := prog p input
  start := .inl (.inl (some 0))
  done := .inr (.inr ())
  start_ne_done := Sum.inl_ne_inr
  prog_done := rfl
  cT := none
  cO := some out
  cT_ne_cO := fun h => nomatch h
  iT := Equiv.refl Sym
  eO := Equiv.refl Bool
  g := g
  noOut := []
  B n := (13 * n + 2) + B n
  B_mono := fun _ _ h => Nat.add_le_add (widthEmitter.B_mono h) (hb h)
  run φ v St hTok hOut hOther := by
    have hTok' : St none = (toks φ).reverse := by simpa using hTok
    have hEmpty (k : K) : St (some k) = [] := by
      by_cases h : k = out
      · subst k; exact hOut
      · exact hOther _ (by simp) (fun e => h (Option.some.inj e))
    let T := SatTokenWords.store (toks φ).reverse []
    have hw := widthEmitter.run φ v T (by simp [T, SatTokenWords.store]) (by rfl)
      (fun k hk₀ hk₁ => by cases k <;> contradiction)
    obtain ⟨w, U, hw, hU⟩ := hw
    have ag : Agree (widthEmbedding input) T St := by
      intro k
      cases k with
      | false =>
        change St none = (toks φ).reverse.map id
        rwa [List.map_id]
      | true => simpa [widthEmbedding, T, SatTokenWords.store] using hEmpty input
    obtain ⟨V, hv, hag, hframe⟩ := runLe_embed (widthLabels p) (embedsWidth p input) hw ag
    have hbegin : widthLabels p widthEmitter.start = (Sum.inl (.inl (some 0)) : Label p) := rfl
    have hend : widthLabels p widthEmitter.done = (Sum.inr (.inl p.start) : Label p) := rfl
    rw [hbegin, hend] at hv
    let X : K → List Bool := update (fun _ => []) input (widthOut φ)
    have hAgree : Agree (downstreamEmbedding K) X V := by
      intro k
      change V (some k) = (X k).map id
      rw [List.map_id]
      by_cases hk : k = input
      · subst k
        have h := hag true
        change V (some input) = (U true).map id at h
        rw [List.map_id] at h
        change U true = (widthOut φ).map id at hU
        rw [List.map_id] at hU
        have hX : X input = widthOut φ := by simp [X]
        exact h.trans (hU.trans hX.symm)
      · have hnot (b : Bool) : (widthEmbedding input).e b ≠ some k := by
          cases b
          · exact fun h => nomatch h
          · exact fun e => hk (Option.some.inj e).symm
        have hX : X k = [] := by simp [X, hk]
        exact (hframe _ hnot).trans ((hEmpty k).trans hX.symm)
    obtain ⟨_, Y, w', hY, hy⟩ := hrun φ _ (StackProgram.close p) Sum.inl (fun _ => .inr ())
      (fun _ => rfl) w
    have hem : Embeds (downstreamEmbedding K) (Sum.inr : p.Lab ⊕ Unit → Label p)
        (StackProgram.close p) (prog p input) := fun _ => Or.inl rfl
    obtain ⟨Z, hz, hZ, -⟩ := runLe_embed Sum.inr hem hY hAgree
    refine ⟨w', Z, hv.trans hz, ?_⟩
    have ho := hZ out
    change Z (some out) = (Y out).map id at ho
    simp only [List.map_id, hy] at ho
    simpa using ho

/-- Lift the downstream polynomial run bound to the complete bitstring pipeline, including
malformed input decoding and the width-rejection branch. -/
theorem isPolyTime_of_runs [Finite K] (p : StackProgram.Code (fun _ : K => Bool) A)
    (input out : K) (ks : List K) (hk : ks.Nodup) (hc : ∀ k, k ∈ ks)
    (g : CNF → List Bool) (B : ℕ → ℕ) (hmono : Monotone B)
    (P : Polynomial ℕ) (hP : ∀ n, B n ≤ P.eval n)
    (hr : ∀ φ : CNF, p.Runs (B (toks φ).length) (update (fun _ => []) input (widthOut φ))
      (fun _ S => S out = g φ)) :
    MetaMathlibExt.ComplexityTheory.IsPolyTime
      (fun x => ((Cslib.CookLevin.decodeCNF x).map g).getD []) := by
  let : Fintype K := Fintype.ofFinite K
  let E := emitter p input out g B hmono hr
  let : Fintype E.K := inferInstanceAs (Fintype (Option K))
  let alph (k : Option K) : Fintype (Alphabet K k) := match k with
    | none => Cslib.Complexity.SatVerifier.Sym.instFintype
    | some _ => inferInstanceAs (Fintype Bool)
  let : ∀ k : E.K, Fintype (E.Γ k) := alph
  let : Fintype p.Lab := p.fin
  let : Fintype E.L := inferInstanceAs (Fintype (Label p))
  let es : List E.K := none :: ks.map some
  have hNodup : es.Nodup := by
    have h : (ks.map some).Nodup := hk.map (Option.some_injective K)
    simp [es, h]
  have hMem (k : E.K) : k ∈ es := by
    change k ∈ (none :: ks.map some)
    cases k
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_map_of_mem (hc _))
  have hp (n : ℕ) : 2 * n + 3 + E.B n ≤
      (Polynomial.C 15 * Polynomial.X + Polynomial.C 5 + P).eval n := by
    change 2 * n + 3 + ((13 * n + 2) + B n) ≤ _
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have h := hP n
    omega
  have h := TokThen.isPolyTime_out (E := E) es hNodup hMem _ hp
  have he : TokThen.out E = fun x => ((Cslib.CookLevin.decodeCNF x).map g).getD [] := by
    funext x
    cases hd : Cslib.CookLevin.decodeCNF x <;> simp [TokThen.out, hd, E]
  exact he ▸ h

end Cslib.Complexity.Karp.Sat3Then

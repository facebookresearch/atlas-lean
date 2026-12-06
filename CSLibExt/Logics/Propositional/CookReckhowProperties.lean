/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Propositional.CookReckhow
public import CSLibExt.Logics.Propositional.NaturalDeduction.Semantics
import CSLibExt.Computability.Complexity.MapFirst

/-!
# Tautologies, boundedness, and p-simulation for Cook–Reckhow systems

Specialize Cook–Reckhow systems to the canonical words of tautologies under a given
formula encoding. The proof-length bound counts symbols, not the bits of their list
encodings. P-simulation is reflexive and transitive and preserves polynomial boundedness
from the simulated system to the simulating system, even across different proof alphabets.

## References

* Stephen A. Cook and Robert A. Reckhow, *The Relative Efficiency of Propositional Proof
  Systems*, Journal of Symbolic Logic 44(1) (1979), 36–50, §1, Definitions 1.3 and 1.5
  and Proposition 1.6, pp. 37–38.
  https://www.cs.toronto.edu/~sacook/homepage/cook_reckhow.pdf
-/

@[expose] public section

namespace Cslib.Complexity

open MetaMathlibExt BitstringEncoding
open Cslib.Logic.LegacyPL (Proposition)

/-- **Language of propositional tautologies.** For a formula encoding $e$ over alphabet $\Sigma$,
this is the image under $e$ of the formulas over natural-number variables that evaluate to true
under every Boolean assignment, interpreting the distinguished bottom atom as false. Only words
actually assigned by the encoder count, even if the decoder accepts other words. -/
def tautologyLanguage {Δ : Type} (e : Computability.Encoding (Proposition (WithBot ℕ)) Δ) :
    Set (List Δ) :=
  e.encode '' {φ | ∀ v : WithBot ℕ → Bool, v ⊥ = false → φ.evalBool v = true}

/-- **Decoding a word in the tautology language.** A word belongs to the language exactly when
it decodes to a formula, re-encoding that formula recovers the word, and the formula is true
under every Boolean valuation that sends the bottom atom to false. -/
theorem mem_tautologyLanguage_iff {Δ : Type}
    {e : Computability.Encoding (Proposition (WithBot ℕ)) Δ} {w : List Δ} :
    w ∈ tautologyLanguage e ↔ ∃ φ, e.decode w = some φ ∧ e.encode φ = w ∧
      ∀ v : WithBot ℕ → Bool, v ⊥ = false → φ.evalBool v = true := by
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    exact ⟨φ, e.decode_encode φ, rfl, hφ⟩
  · rintro ⟨φ, _, hw, hφ⟩
    exact ⟨φ, hφ, hw⟩

/-- **A propositional proof system.** For a formula encoding over a finite alphabet $\Sigma$
with a canonical bitstring encoding of its symbols, this is a Cook–Reckhow system on the
finite proof alphabet $\Gamma$ (also with a canonical bitstring encoding) whose conclusions
are exactly the encoded propositional tautologies. The parent projection exposes the
underlying Cook–Reckhow system at that language. No efficiency condition is imposed on the
formula encoding itself. -/
structure PropositionalProofSystem (Γ : Type) {Δ : Type} [Fintype Γ] [Fintype Δ]
    [BitstringEncoding Γ] [BitstringEncoding Δ]
    (e : Computability.Encoding (Proposition (WithBot ℕ)) Δ) extends
    CookReckhowSystem Γ (tautologyLanguage e)

namespace CookReckhowSystem

variable {Γ₁ Γ₂ Γ₃ Δ : Type} [Fintype Γ₁] [Fintype Γ₂] [Fintype Γ₃] [Fintype Δ]
  [BitstringEncoding Γ₁] [BitstringEncoding Γ₂] [BitstringEncoding Γ₃] [BitstringEncoding Δ]
  {L : Set (List Δ)}

/-- **Polynomially bounded proof system.** A Cook–Reckhow system $P$ for $L$ is polynomially
bounded if a single polynomial $p$ with natural coefficients bounds the proof length in symbols:
for every $y \in L$ there is a proof $x$ with $P(x) = y$ and $|x| \le p(|y|)$.

Source: Cook and Reckhow, §1, Definition 1.3, p. 37. -/
def PolynomiallyBounded (P : CookReckhowSystem Γ₁ L) : Prop :=
  ∃ p : Polynomial ℕ, ∀ y ∈ L, ∃ x, P.prove x = y ∧ x.length ≤ p.eval y.length

/-- **Bounded proofs cover the language.** A proof system is polynomially bounded exactly when,
for some natural-coefficient polynomial $p$, the image of the proof words of length at most
$p$ of their conclusion length is the whole language. Lengths count symbols. -/
theorem polynomiallyBounded_iff_image (P : CookReckhowSystem Γ₁ L) :
    P.PolynomiallyBounded ↔ ∃ p : Polynomial ℕ,
      P.prove '' {x | x.length ≤ p.eval (P.prove x).length} = L := by
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨p, Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨x, _, rfl⟩
      exact P.mem_iff_exists_proof.mpr ⟨x, rfl⟩
    · intro y hy
      obtain ⟨x, rfl, hx⟩ := hp y hy
      exact ⟨x, hx, rfl⟩
  · rintro ⟨p, hp⟩
    refine ⟨p, fun y hy ↦ ?_⟩
    rw [← hp] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, rfl, hx⟩

/-- **Polynomial-time simulation.** A Cook–Reckhow system $P_2$ p-simulates a system $P_1$ for
the same language if a polynomial-time map $g$ from the first proof alphabet's words to the
second's satisfies $P_2 \circ g = P_1$ as maps from proof words to conclusions.

Source: Cook and Reckhow, §1, Definition 1.5, p. 38. -/
def PSimulates (P₂ : CookReckhowSystem Γ₂ L) (P₁ : CookReckhowSystem Γ₁ L) : Prop :=
  ∃ g : List Γ₁ → List Γ₂, IsPolyTime g ∧ P₂.prove ∘ g = P₁.prove

/-- **Pointwise criterion for p-simulation.** The second proof system p-simulates the first
exactly when a polynomial-time translation preserves the conclusion of every proof word. -/
theorem pSimulates_iff {P₂ : CookReckhowSystem Γ₂ L} {P₁ : CookReckhowSystem Γ₁ L} :
    P₂.PSimulates P₁ ↔ ∃ g : List Γ₁ → List Γ₂, IsPolyTime g ∧
      ∀ x, P₂.prove (g x) = P₁.prove x := by
  simp only [PSimulates, funext_iff, Function.comp_apply]

end CookReckhowSystem

/-- **Polynomial-time identity on encoded values.** When a type has a canonical bitstring
encoding, its identity function is polynomial-time with that encoding on both sides. -/
theorem isPolyTime_id {α : Type} [BitstringEncoding α] : IsPolyTime (id : α → α) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

open Turing TM2Program in
private def constMachine (out : List Bool) : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  m _ := .pop () (fun _ b ↦ b) <|
    .branch Option.isSome (.goto fun _ ↦ ()) (pushList () out.reverse .halt)

open Turing TM2Program Function in
private theorem constMachine_run (out input : List Bool) (v : Option Bool) :
    Run (constMachine out).m (input.length + 1)
      ⟨some (), v, fun _ ↦ input⟩ (haltList (constMachine out) out) := by
  induction input generalizing v with
  | nil =>
      apply Run.single
      change TM2.stepAux
        (pushList (Γ := fun _ : Unit ↦ Bool) (Λ := Unit) () out.reverse .halt)
        none (fun _ ↦ []) = _
      rw [stepAux_pushList]
      simp only [List.reverse_reverse, List.append_nil, TM2.stepAux, haltList, constMachine]
      congr 1
  | cons b input ih =>
      apply Run.head _ (ih (some b))
      simp only [constMachine, TM2.step, TM2.stepAux, List.head?_cons, Option.isSome_some,
        List.tail_cons, cond_eq_ite, ↓reduceIte, Option.some.injEq, TM2.Cfg.mk.injEq, funext_iff,
        true_and]
      intro k
      cases k
      rfl

/-- **Polynomial-time constant maps.** Between types with canonical bitstring encodings, a map
returning one fixed value is polynomial-time. -/
theorem isPolyTime_const {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (y : β) :
    IsPolyTime (fun _ : α ↦ y) := by
  refine ⟨{
    tm := constMachine (bitEncode y)
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := Polynomial.X + 1
    outputsFun := fun x ↦ ?_ }⟩
  change Turing.TM2OutputsInTime (constMachine (bitEncode y))
    ((bitEncode x).map id) (some ((bitEncode y).map id))
    ((Polynomial.X + 1).eval (bitEncode x).length)
  erw [List.map_id, List.map_id, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  have hinit : Turing.initList (constMachine (bitEncode y)) (bitEncode x) =
      ⟨some (), none, fun _ ↦ bitEncode x⟩ := by
    unfold Turing.initList
    congr 1
  refine ⟨⟨_, ?_⟩, le_rfl⟩
  rw [hinit]
  exact constMachine_run (bitEncode y) (bitEncode x) none

namespace CookReckhowSystem

variable {Γ₁ Γ₂ Γ₃ Δ : Type} [Fintype Γ₁] [Fintype Γ₂] [Fintype Γ₃] [Fintype Δ]
  [BitstringEncoding Γ₁] [BitstringEncoding Γ₂] [BitstringEncoding Γ₃] [BitstringEncoding Δ]
  {L : Set (List Δ)}

/-- **Reflexivity of p-simulation.** A Cook–Reckhow proof system p-simulates itself, with the
identity translation on its proof words. -/
theorem pSimulates_refl (P : CookReckhowSystem Γ₁ L) : P.PSimulates P :=
  pSimulates_iff.mpr ⟨id, isPolyTime_id, fun _ ↦ rfl⟩

/-- **Transitivity of p-simulation.** If $P_3$ p-simulates $P_2$ and $P_2$ p-simulates $P_1$,
all for the same language, then $P_3$ p-simulates $P_1$. Their proof alphabets may differ. -/
theorem PSimulates.trans {P₃ : CookReckhowSystem Γ₃ L} {P₂ : CookReckhowSystem Γ₂ L}
    {P₁ : CookReckhowSystem Γ₁ L} (h₃₂ : P₃.PSimulates P₂) (h₂₁ : P₂.PSimulates P₁) :
    P₃.PSimulates P₁ := by
  obtain ⟨g, hg, h₂₁⟩ := pSimulates_iff.mp h₂₁
  obtain ⟨h, hh, h₃₂⟩ := pSimulates_iff.mp h₃₂
  exact pSimulates_iff.mpr ⟨h ∘ g, hg.comp hh, fun x ↦ (h₃₂ (g x)).trans (h₂₁ x)⟩

private theorem bitEncode_list {α : Type} [BitstringEncoding α] (xs : List α) :
    bitEncode xs = ((xs.map bitEncode).map delimit).flatten := rfl

private theorem length_le_bitEncode_length {α : Type} [BitstringEncoding α] (xs : List α) :
    xs.length ≤ (bitEncode xs).length := by
  simpa only [bitEncode_list, List.length_map] using
    length_le_length_flatten_delimit (xs.map bitEncode)

private theorem bitEncode_length_le {α : Type} [Finite α] [BitstringEncoding α] :
    ∃ c : ℕ, ∀ xs : List α, (bitEncode xs).length ≤ c * xs.length := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let size (a : α) := (delimit (bitEncode a)).length
  let c := Finset.univ.sup size
  have hc (a : α) : size a ≤ c := Finset.le_sup (f := size) (Finset.mem_univ a)
  refine ⟨c, fun xs ↦ ?_⟩
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
      simp only [bitEncode_list, List.map_cons, List.flatten_cons, List.length_append,
        List.length_cons, Nat.mul_succ] at ih ⊢
      rw [Nat.add_comm (c * xs.length) c]
      exact Nat.add_le_add (hc a) ih

private theorem polyTime_length_bound {α β : Type} [Finite α]
    [BitstringEncoding α] [BitstringEncoding β] {g : List α → List β} (hg : IsPolyTime g) :
    ∃ q : Polynomial ℕ, ∀ x, (g x).length ≤ q.eval x.length := by
  obtain ⟨c, hc⟩ := bitEncode_length_le (α := α)
  obtain ⟨M⟩ := hg
  let q := TM2Composition.midPoly M
  refine ⟨q.comp (Polynomial.C c * Polynomial.X), fun x ↦ ?_⟩
  rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  exact (length_le_bitEncode_length (g x)).trans
    ((Preimage.output_length_le M x).trans (TM2Composition.eval_mono q (hc x)))

/-- **Polynomial boundedness transfers along p-simulation.** If $P_2$ p-simulates a polynomially
bounded system $P_1$ for the same language, then $P_2$ is polynomially bounded in symbol lengths.
The two proof alphabets need not coincide.

Source: Cook and Reckhow, §1, Proposition 1.6, p. 38. -/
theorem PSimulates.polynomiallyBounded {P₂ : CookReckhowSystem Γ₂ L} {P₁ : CookReckhowSystem Γ₁ L}
    (h : P₂.PSimulates P₁) (hP₁ : P₁.PolynomiallyBounded) : P₂.PolynomiallyBounded := by
  obtain ⟨g, hg, hcomm⟩ := pSimulates_iff.mp h
  obtain ⟨q, hq⟩ := polyTime_length_bound hg
  obtain ⟨p, hp⟩ := hP₁
  refine ⟨q.comp p, fun y hy ↦ ?_⟩
  obtain ⟨x, hxy, hx⟩ := hp y hy
  exact ⟨g x, (hcomm x).trans hxy, by
    rw [Polynomial.eval_comp]
    exact (hq x).trans (TM2Composition.eval_mono q hx)⟩

end CookReckhowSystem

end Cslib.Complexity

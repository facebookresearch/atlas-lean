/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Classes

@[expose] public section

namespace Cslib.LossyCodeWanted

open MetaMathlibExt MetaMathlibExt.BitstringEncoding Cslib.Complexity
open Cslib.Complexity.Classes
  (ACGate WellFormedCircuit circuitEval acGateToPair SerialCircuit langOf)

/-- Finite fan-in Boolean gates over the basis of constants, NOT, AND and OR. -/
def BooleanGate {n : ℕ} : ACGate n → Prop
  | .andGate inputs | .orGate inputs => inputs.length ≤ 2
  | .modGate _ _ => False
  | _ => True

/-- A Boolean circuit with an ordered tuple of output wires. -/
structure Circuit (inputs outputs : ℕ) where
  gates : List (ACGate inputs)
  wellFormed : WellFormedCircuit gates
  boolean : ∀ g ∈ gates, BooleanGate g
  wires : Fin outputs → Fin gates.length

/-- Evaluate the selected output wires using the existing flat-circuit evaluator. -/
def Circuit.eval {n k : ℕ} (C : Circuit n k) (z : Fin n → Bool) : Fin k → Bool :=
  fun i => (circuitEval C.gates z).getD (C.wires i).val false

/-- The standard serial gate representation, with input arity and output-wire indices. -/
abbrev CircuitDescription := ℕ × (SerialCircuit × List ℕ)

/-- Serialize a circuit using the existing gate encoding. -/
def Circuit.description {n k : ℕ} (C : Circuit n k) : CircuitDescription :=
  (n, (C.gates.map acGateToPair, List.ofFn fun i => (C.wires i).val))

/-- A LossyCode instance compresses `n + 1` bits to `n` bits and decompresses them. -/
structure LossyCode where
  n : ℕ
  compressor : Circuit (n + 1) n
  decompressor : Circuit n (n + 1)

/-- A solution is a string that fails to reconstruct. -/
def LossyCode.IsSolution (I : LossyCode) (z : Fin (I.n + 1) → Bool) : Prop :=
  I.decompressor.eval (I.compressor.eval z) ≠ z

/-- An instance description uses the canonical natural-number, product and list encodings. -/
def LossyCode.description (I : LossyCode) : ℕ × (CircuitDescription × CircuitDescription) :=
  (I.n, (I.compressor.description, I.decompressor.description))

/-- At least half the strings fail to reconstruct after losing one bit. -/
theorem LossyCode.solutions_dense (I : LossyCode) :
    2 * Set.ncard {z | I.IsSolution z} ≥ 2 ^ (I.n + 1) := by
  classical
  let fixed : Set (Fin (I.n + 1) → Bool) :=
    {z | I.decompressor.eval (I.compressor.eval z) = z}
  have hsub : fixed ⊆ I.decompressor.eval '' Set.univ := by
    intro z hz
    exact ⟨I.compressor.eval z, Set.mem_univ _, hz⟩
  have hfixed : fixed.ncard ≤ 2 ^ I.n := by
    calc
      fixed.ncard ≤ (I.decompressor.eval '' Set.univ).ncard := Set.ncard_le_ncard hsub
      _ ≤ (Set.univ : Set (Fin I.n → Bool)).ncard := Set.ncard_image_le
      _ = 2 ^ I.n := by simp [Nat.card_eq_fintype_card]
  have htotal : fixedᶜ.ncard + fixed.ncard = 2 ^ (I.n + 1) := by
    simpa [Nat.card_eq_fintype_card, Fintype.card_fun] using
      Set.ncard_compl_add_ncard fixed
  change 2 * fixedᶜ.ncard ≥ 2 ^ (I.n + 1)
  rw [pow_succ] at htotal ⊢
  omega

/-- Every LossyCode instance has a solution. -/
theorem LossyCode.exists_solution (I : LossyCode) : ∃ z, I.IsSolution z := by
  have hdense := I.solutions_dense
  have hpositive : 0 < Set.ncard {z | I.IsSolution z} := by
    have hpow : 0 < 2 ^ (I.n + 1) := by positivity
    omega
  exact Set.nonempty_of_ncard_ne_zero (s := {z | I.IsSolution z}) (Nat.ne_of_gt hpositive)

/-- A function complexity class, measured on the repository's canonical bitstring encodings. -/
abbrev FunctionClass :=
  {α β : Type} → [BitstringEncoding α] → [BitstringEncoding β] → (α → β) → Prop

/-- Closure under composition, pairing and the elementary bookkeeping used in lossy reductions.
All admitted functions are computable on their canonical encodings. -/
structure Closed (𝒞 : FunctionClass) : Prop where
  computable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
      (f : α → β) : 𝒞 f →
    Nonempty (Turing.TM2Computable (bitEncode (α := α)) (bitEncode (α := β)) f)
  constant {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (b : β) :
    𝒞 (fun _ : α => b)
  comp {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
      [BitstringEncoding γ] (f : α → β) (g : β → γ) : 𝒞 f → 𝒞 g → 𝒞 (g ∘ f)
  pair {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
      [BitstringEncoding γ] (f : α → β) (g : α → γ) :
    𝒞 f → 𝒞 g → 𝒞 (fun x => (f x, g x))
  fst {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    𝒞 (Prod.fst : α × β → α)
  snd {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    𝒞 (Prod.snd : α × β → β)
  coin_template : 𝒞 (fun outputs : List ℕ => outputs.map fun _ => false)
  equal : 𝒞 (fun p : List Bool × List Bool => decide (p.1 = p.2))
  trial : 𝒞 (fun p : Bool × Bool => if p.1 then (false, false) else (true, p.2))

/-- A reduction constructs instances, evaluates their circuits in `𝒞`, and
recovers the correct decision from every solution. Evaluators receive circuit descriptions,
so their resource bounds cannot depend on unencoded circuit data. -/
structure LossyReduction (𝒞 : FunctionClass) (L : DecisionProblem) where
  instanceFor : List Bool → LossyCode
  compress : CircuitDescription × List Bool → List Bool
  decompress : CircuitDescription × List Bool → List Bool
  recover : List Bool × List Bool → Bool
  construction_in : 𝒞 (fun x => (instanceFor x).description)
  compress_in : 𝒞 compress
  decompress_in : 𝒞 decompress
  recover_in : 𝒞 recover
  compress_correct : ∀ x (z : Fin ((instanceFor x).n + 1) → Bool),
    compress ((instanceFor x).compressor.description, List.ofFn z) =
      List.ofFn ((instanceFor x).compressor.eval z)
  decompress_correct : ∀ x (z : Fin (instanceFor x).n → Bool),
    decompress ((instanceFor x).decompressor.description, List.ofFn z) =
      List.ofFn ((instanceFor x).decompressor.eval z)
  recover_correct : ∀ x (z : Fin ((instanceFor x).n + 1) → Bool),
    (instanceFor x).IsSolution z → recover (x, List.ofFn z) = L x

/-- The decision languages computable in `𝒞`. -/
def Languages (𝒞 : FunctionClass) : Set (Set (List Bool)) :=
  {L | ∃ f : DecisionProblem, 𝒞 f ∧ langOf f = L}

/-- `LOSSY[𝒞]`: decision languages `𝒞`-reducible to lossy coding, with construction and
circuit evaluation in `𝒞`. -/
def LOSSYIn (𝒞 : FunctionClass) : Set (Set (List Bool)) :=
  {L | ∃ f : DecisionProblem, langOf f = L ∧ Nonempty (LossyReduction 𝒞 f)}

/-- `LOSSY` is the polynomial-time specialization of `LOSSY[𝒞]`; polynomial-time
construction bounds both circuit descriptions and the number of solution bits. -/
def LOSSY : Set (Set (List Bool)) := LOSSYIn (@IsPolyTime)

/-- Zero-error randomized `𝒞`, in the constant-success trial formulation: the first output
bit reports success, the second reports the answer, and successful trials are always correct.
The random-string length is the length of a template computed in `𝒞`; the random string
may be reread during the trial. For polynomial time the length is polynomially bounded. -/
def ZPIn (𝒞 : FunctionClass) : Set (Set (List Bool)) :=
  {L | ∃ f : DecisionProblem, langOf f = L ∧
    ∃ coins : List Bool → List Bool, ∃ A : List Bool × List Bool → Bool × Bool,
      𝒞 coins ∧ 𝒞 A ∧ ∀ x,
        (∀ r : Fin (coins x).length → Bool,
          (A (x, List.ofFn r)).1 = true → (A (x, List.ofFn r)).2 = f x) ∧
        2 * Set.ncard {r : Fin (coins x).length → Bool |
          (A (x, List.ofFn r)).1 = true} ≥ 2 ^ (coins x).length}

/-- Lossy coding gives `𝒞 ⊆ LOSSY[𝒞] ⊆ ZP-𝒞` for function classes closed under the
compositions and elementary bookkeeping in `Closed`. In particular,
`P ⊆ LOSSY ⊆ ZPP`, using the existing multi-tape `P` and `ZPP`, transported to languages
by `langOf`. The general statement concerns decision languages. `LossyCode` uses lengths
`n + 1` and `n` to exclude the zero-input case; its counting bound and totality are
`LossyCode.solutions_dense` and `LossyCode.exists_solution`. Circuits use the finite fan-in
Boolean basis of constants, NOT, AND and OR. The randomized formulation permits rereading
its random string and repeating constant-success trials.

Sources: James Cook, Jiatu Li, Ian Mertz and Edward Pyne, "The Structure of Catalytic Space:
Capturing Randomness and Time via Compression", STOC 2025, ECCC TR24-106;
Aryan Agarwala and Ian Mertz, "Bipartite Matching is in Catalytic Logspace", §1.2,
arXiv:2504.09991 (2025), ECCC TR25-048. -/
theorem_wanted lossyCode_class_inclusions_wanted :
    (∀ 𝒞 : FunctionClass, Closed 𝒞 →
      Languages 𝒞 ⊆ LOSSYIn 𝒞 ∧ LOSSYIn 𝒞 ⊆ ZPIn 𝒞) ∧
    (Cslib.Turing.MultiTapeTM.Classes.P ⊆ LOSSY ∧
      LOSSY ⊆ {L | ∃ f ∈ Cslib.Complexity.Classes.ZPP, langOf f = L})

end Cslib.LossyCodeWanted

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Circuit.Basic
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Data.Matrix.Mul
import Cslib.Computability.Circuit.Synthesis

/-!
# Affine Boolean functions and XOR circuits

Evaluating an XOR circuit on coefficient vectors gives an affine expression for each output.
Conversely, one can synthesize such an expression from its constant bit and the input wires
with nonzero coefficient. Binary NAND can perform the same synthesis when an input wire is
available, but its own two-input truth table is not affine.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, version of 6 December 2023,
Exercise 4.12, pp. 183–184, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>, asks which
functions XOR-CIRC and NAND-CIRC can compute relative to each other.
-/

@[expose] public section

namespace Cslib.Circuits.XorCirc

/-- **Gate basis for XOR circuits.** There are two nullary operations, one for each Boolean
constant (`some b`), and one binary operation for exclusive OR (`none`).

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, version of 6 December 2023,
Exercise 4.12, pp. 183–184, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>. -/
abbrev signature : Signature where
  Op := Option Bool
  Arity
    | some _ => 0
    | none => 2

/-- **Evaluation of XOR gates.** The gate labelled by a bit returns that bit, and the binary
gate returns $x_0 \oplus x_1$.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, version of 6 December 2023,
Exercise 4.12, pp. 183–184, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>. -/
def interpretation : Interpretation signature Bool
  | some b, _ => b
  | none, x => x 0 ^^ x 1

/-- **Affine Boolean function.** A Boolean function of $n$ bits is affine if it has the form
$f(x)=b+\sum_{i=0}^{n-1} a_i x_i$, where the coefficients and bias are bits, addition is XOR,
and multiplication is AND.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, version of 6 December 2023,
Exercise 4.12, pp. 183–184, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>, asks for a
comparison of XOR and NAND; this definition gives the normal form used in the comparison. -/
def IsAffine {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop :=
  ∃ (b : Bool) (a : Fin n → Bool), ∀ x, f x = b + dotProduct a x

variable {n m : ℕ}

-- Interpret wires as pairs consisting of a bias and a coefficient vector.
private def symbolic (n : ℕ) : Interpretation signature (Bool × (Fin n → Bool))
  | some b, _ => (b, 0)
  | none, u => u 0 + u 1

private def specialize (x : Fin n → Bool) : Homomorphism (symbolic n) interpretation where
  map c := c.1 + dotProduct c.2 x
  homomorphic op u := by
    cases op with
    | some b => change b + dotProduct 0 x = b; simp
    | none =>
      change (u 0).1 + (u 1).1 + dotProduct ((u 0).2 + (u 1).2) x =
        ((u 0).1 + dotProduct (u 0).2 x) + ((u 1).1 + dotProduct (u 1).2 x)
      rw [add_dotProduct]
      ac_rfl

private theorem affine_output (c : Circuit signature n m) (j : Fin m) :
    IsAffine (fun x => c.eval interpretation x j) := by
  let vars (i : Fin n) : Bool × (Fin n → Bool) := (0, Pi.single i 1)
  let v := c.eval (symbolic n) vars j
  refine ⟨v.1, v.2, fun x => ?_⟩
  have h : (specialize x).map ∘ vars = x := by funext i; simp [specialize, vars, Function.comp]
  exact (h ▸ congrFun (c.map_eval (specialize x) vars) j).symm

-- Synthesize a dot product in any basis providing a constant seed and an XOR step.
private abbrev CanBuild {σ : Signature} (I : Interpretation σ Bool) (f : (Fin n → Bool) → Bool) :=
  ∃ k, Synthesis I (inputs n) {f} k

private theorem build_affine {σ : Signature} {I : Interpretation σ Bool}
    (seed : ∀ b : Bool, CanBuild (n := n) I (fun _ => b))
    (add : ∀ {f g : (Fin n → Bool) → Bool}, CanBuild I f → CanBuild I g →
      CanBuild I (fun x => f x + g x)) {f : (Fin n → Bool) → Bool} (hf : IsAffine f) :
    CanBuild I f := by
  obtain ⟨b, a, h⟩ := hf
  have build (s : Finset (Fin n)) : CanBuild I (fun x => b + ∑ i ∈ s, a i * x i) := by
    induction s using Finset.induction_on with
    | empty => simpa using seed b
    | insert i s hi ih =>
      cases ha : a i with
      | false => simpa [Finset.sum_insert hi, ha, ← Bool.zero_eq_false] using ih
      | true =>
        have proj : CanBuild I (fun x => x i) := ⟨0, Synthesis.of_mem ⟨i, rfl⟩⟩
        simpa [Finset.sum_insert hi, ha, ← Bool.one_eq_true, add_left_comm] using add proj ih
  simpa only [funext h, dotProduct] using build Finset.univ

/-- **One-output XOR circuits compute exactly the affine Boolean functions.** For any input
arity $n$, including $0$, a circuit over binary XOR and the two bit constants computes $f$
if and only if $f$ is a constant bit plus a sum of selected input bits modulo $2$.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, version of 6 December 2023,
Exercise 4.12, pp. 183–184, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>, asks for a
comparison with NAND. The affine normal form gives the characterization used here. -/
theorem exists_circuit_iff_isAffine (f : (Fin n → Bool) → Bool) :
    (∃ c : Circuit signature n 1, c.Computes interpretation (single f)) ↔ IsAffine f := by
  constructor
  · rintro ⟨c, hc⟩
    have he : (fun x => c.eval interpretation x 0) = f := funext fun x => congrFun (hc x) 0
    exact he ▸ affine_output c 0
  · intro hf
    have seed (b : Bool) : CanBuild (n := n) interpretation (fun _ => b) :=
      ⟨1, Synthesis.nullary (I := interpretation) (some b) rfl⟩
    obtain ⟨k, hk⟩ := build_affine seed (fun ⟨_, hf⟩ ⟨_, hg⟩ => ⟨_, hf.binary hg none⟩) hf
    obtain ⟨c, hc, -⟩ := hk.exists_circuit
    exact ⟨c, hc⟩

local notation "Nand" => (Signature.mk Unit (fun _ => 2))
local notation "evalNand" => ((fun _ x => !(x 0 && x 1)) : Interpretation Nand Bool)

private theorem nand_seed (hn : 0 < n) (b : Bool) : CanBuild (n := n) evalNand (fun _ => b) := by
  let i : Fin n := ⟨0, hn⟩
  have p : Synthesis evalNand (inputs n) {fun x => x i} 0 := Synthesis.of_mem ⟨i, rfl⟩
  have t : Synthesis evalNand (inputs n) {fun _ => true} 2 := by
    simpa using p.binary (p.unary ()) ()
  cases b with
  | true => exact ⟨2, t⟩
  | false => exact ⟨3, t.unary ()⟩

private theorem nand_add {f g : (Fin n → Bool) → Bool} (hf : CanBuild evalNand f)
    (hg : CanBuild evalNand g) : CanBuild evalNand (fun x => f x + g x) := by
  obtain ⟨_, p⟩ := hf
  obtain ⟨_, q⟩ := hg
  -- Build the two arguments just once; all NAND steps below may read their wires.
  have pf : Synthesis evalNand {f, g} {f} 0 := Synthesis.of_mem (by simp)
  have qg : Synthesis evalNand {f, g} {g} 0 := Synthesis.of_mem (by simp)
  have t := pf.binary qg ()
  have h (a b : Bool) : a + b = !((!(a && !(a && b))) && (!(b && !(a && b)))) := by
    cases a <;> cases b <;> rfl
  simp only [h]
  exact ⟨_, p.combine q ((pf.binary t ()).binary (qg.binary t ()) ())⟩

/-- **NAND simulates XOR circuits on nonempty input tuples.** Given any XOR circuit on $n>0$
input bits with $m$ output wires, there is a circuit on the same inputs with the same $m$
output values that uses binary NAND alone, without primitive constants.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, version of 6 December 2023,
Exercise 4.12, pp. 183–184, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>, asks to
compare the two languages; the positive-input condition allows constants to be synthesized. -/
theorem exists_nand_simulation (hn : 0 < n) (c : Circuit signature n m) :
    ∃ d : Circuit Nand n m, d.Computes evalNand (c.eval interpretation) := by
  choose k hk using fun j => build_affine (nand_seed hn) nand_add (affine_output c j)
  obtain ⟨d, hd, -⟩ := (Synthesis.family _ k hk).exists_circuit_outputs
  exact ⟨d, hd⟩

/-- **Binary NAND and AND are not affine.** Neither the NAND nor the AND of two independent
input bits can be written as an affine Boolean function of those bits.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, version of 6 December 2023,
Exercise 4.12, pp. 183–184, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>, asks for the
comparison; these are the nonaffine witnesses. -/
theorem not_isAffine_nand_and :
    (¬ IsAffine (fun x : Fin 2 → Bool => !(x 0 && x 1))) ∧
    (¬ IsAffine (fun x : Fin 2 → Bool => x 0 && x 1)) := by
  unfold IsAffine
  decide +kernel

/-- **Binary NAND separates the two circuit bases.** The function
$(x_0,x_1)\mapsto\neg(x_0\land x_1)$ has a one-output circuit over binary NAND, but no
one-output circuit over XOR and the two constants.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, version of 6 December 2023,
Exercise 4.12, pp. 183–184, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>, asks to
compare the functions computed by XOR-CIRC and NAND-CIRC. -/
theorem nand_separates :
    (∃ d : Circuit Nand 2 1, d.Computes evalNand (single fun x => !(x 0 && x 1))) ∧
    ¬ ∃ c : Circuit signature 2 1, c.Computes interpretation (single fun x => !(x 0 && x 1)) := by
  refine ⟨⟨⟨.gate .empty ⟨(), Wire.input⟩, fun _ => .gate 0⟩, fun _ => rfl⟩, ?_⟩
  exact not_isAffine_nand_and.1 ∘ (exists_circuit_iff_isAffine _).mp

end Cslib.Circuits.XorCirc

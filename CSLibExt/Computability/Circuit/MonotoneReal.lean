/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Circuit.MonotoneRealBasis
public import Cslib.Computability.Circuit.Boolean.Basic

/-!
# Monotone real circuits

All gates have two real inputs and can compute any coordinatewise nondecreasing real function.
Boolean inputs enter as $0$ and $1$. Here, a real output is converted to a bit by an inclusive
threshold: the output is true at or above that threshold. Haken and Cook instead use a
Boolean-valued final gate. Evaluation is monotone in the input bits. Substituting minimum and
maximum for binary AND and OR gives a circuit of the same size with threshold $1$.

With no inputs there is no circuit: neither a first gate nor a designated output wire can be
supplied.

## References

* Armin Haken and Stephen A. Cook, *An Exponential Lower Bound for the Size of Monotone Real
  Circuits*, Journal of Computer and System Sciences 58(2) (1999), 326–335, §2 (author copy)
  for the binary gates, $0/1$ inputs, and Boolean-valued final gate.
* Pavel Pudlák, *Lower bounds for resolution and cutting plane proofs and monotone computations*,
  Journal of Symbolic Logic 62(3) (1997), 981–998, abstract (p. 981), for the connection to cutting
  planes. The interpolation construction itself is not formalized here.
-/

public section

namespace Cslib.Circuits

/-- **Monotone real circuit.** A finite acyclic circuit with $n$ input wires, one designated
output wire, and a real threshold. Its gates compute arbitrary coordinatewise nondecreasing maps
$\mathbb R^2 \to \mathbb R$. Each gate reads two input or earlier gate wires, with repetitions
allowed. The designated output wire may itself be an input.

For evaluation on Boolean inputs, `MonotoneRealCircuit.apply_eq_true_iff` gives the inclusive
threshold rule on the $0/1$ encoding. -/
structure MonotoneRealCircuit (n : ℕ) where
  /-- The circuit of binary monotone real gates with a single designated output. -/
  circuit : Circuit monotoneRealSignature n 1
  /-- The real threshold used in Boolean evaluation. -/
  threshold : ℝ

namespace MonotoneRealCircuit

private abbrev bit (b : Bool) : ℝ := if b then 1 else 0

/-- **Boolean evaluation of a monotone real circuit.** Applying a circuit to Boolean inputs
returns true when its real output on the corresponding $0/1$ inputs is at least its threshold,
and false otherwise. -/
@[irreducible]
noncomputable instance instCoeFun {n : ℕ} :
    CoeFun (MonotoneRealCircuit n) (fun _ => (Fin n → Bool) → Bool) where
  coe c x := by
    classical
    exact decide (c.threshold ≤ c.circuit.eval monotoneRealInterpretation
      (fun i => if x i then 1 else 0) 0)

/-- **Threshold test for a monotone real circuit.** The Boolean output is true if and only if the
real output on the $0/1$ encoding of the inputs is greater than or equal to the threshold. -/
theorem apply_eq_true_iff {n : ℕ} (c : MonotoneRealCircuit n) (x : Fin n → Bool) :
    c x = true ↔ c.threshold ≤ c.circuit.eval monotoneRealInterpretation
      (fun i => if x i then 1 else 0) 0 := by
  unfold instCoeFun
  exact decide_eq_true_iff

private theorem trace_mono {n k : ℕ} (p : Program monotoneRealSignature n k)
    {x y : Fin n → ℝ} (h : x ≤ y) :
    ∀ w, p.trace monotoneRealInterpretation x w ≤ p.trace monotoneRealInterpretation y w := by
  induction p with
  | empty =>
    intro w
    cases w with
    | input i => exact h i
    | gate i => exact i.elim0
  | @gate k p line ih =>
    intro w
    refine Wire.lastCases ?_ (fun w => ?_) w
    · simp only [Program.trace_gateWire, Program.gateFunction_apply, Program.eval_gate_last]
      obtain ⟨f, a, b, rfl⟩ := line.exists_monotoneReal
      rw [Line.eval_monotoneReal, Line.eval_monotoneReal]
      exact f.monotone ⟨ih a, ih b⟩
    · simpa only [Program.trace_gate_castSucc] using ih w

private theorem bit_mono : Monotone bit := by
  intro a b h
  cases a <;> cases b
  · exact le_rfl
  · exact zero_le_one
  · cases Bool.eq_false_of_le_false h
  · exact le_rfl

/-- **Monotonicity of Boolean evaluation.** For any monotone real circuit, changing any subset
of its input bits from false to true cannot change its output from true to false. -/
theorem monotone {n : ℕ} (c : MonotoneRealCircuit n) : Monotone (fun x => c x) := by
  intro x y h
  change c x ≤ c y
  by_cases hx : c x = true
  · have hy : c y = true := (c.apply_eq_true_iff y).mpr <|
      ((c.apply_eq_true_iff x).mp hx).trans <|
        trace_mono c.circuit.program (fun i => bit_mono (h i)) (c.circuit.outputs 0)
    rw [hx, hy]
  · simp [Bool.eq_false_of_not_eq_true hx]

private theorem liftBooleanLine {n k : ℕ} (l : Line Boolean.signature n k)
    (h : l.op = .and ∨ l.op = .or) :
    ∃ l' : Line monotoneRealSignature n k, ∀ (x : Fin n → Bool) (y : Fin k → Bool),
      l'.eval monotoneRealInterpretation (bit ∘ x) (bit ∘ y) =
        bit (l.eval Boolean.interpretation x y) := by
  have wire_bit (x : Fin n → Bool) (y : Fin k → Bool) (w : Wire n k) :
      Wire.elim (bit ∘ x) (bit ∘ y) w = bit (Wire.elim x y w) := by
    cases w <;> rfl
  rcases l with ⟨op, wires⟩
  cases op with
  | const b => simp at h
  | not => simp at h
  | and =>
    refine ⟨Line.monotoneReal ⟨fun p => min p.1 p.2, fun _ _ h => min_le_min h.1 h.2⟩
      (wires 0) (wires 1), fun x y => ?_⟩
    simp only [Line.eval_monotoneReal, wire_bit]
    change min (bit (Wire.elim x y (wires 0))) (bit (Wire.elim x y (wires 1))) =
      bit (Wire.elim x y (wires 0) && Wire.elim x y (wires 1))
    cases Wire.elim x y (wires 0) <;> cases Wire.elim x y (wires 1) <;> simp [bit, zero_le_one]
  | or =>
    refine ⟨Line.monotoneReal ⟨fun p => max p.1 p.2, fun _ _ h => max_le_max h.1 h.2⟩
      (wires 0) (wires 1), fun x y => ?_⟩
    simp only [Line.eval_monotoneReal, wire_bit]
    change max (bit (Wire.elim x y (wires 0))) (bit (Wire.elim x y (wires 1))) =
      bit (Wire.elim x y (wires 0) || Wire.elim x y (wires 1))
    cases Wire.elim x y (wires 0) <;> cases Wire.elim x y (wires 1) <;> simp [bit, zero_le_one]

private theorem liftBooleanProgram {n k : ℕ} (p : Program Boolean.signature n k)
    (h : ∀ i, (p.lines i).op = .and ∨ (p.lines i).op = .or) :
    ∃ q : Program monotoneRealSignature n k, ∀ (x : Fin n → Bool) (i : Fin k),
      q.eval monotoneRealInterpretation (bit ∘ x) i = bit (p.eval Boolean.interpretation x i) := by
  induction p with
  | empty => exact ⟨.empty, fun _ i => i.elim0⟩
  | @gate k p line ih =>
    obtain ⟨q, hq⟩ := ih fun i => by simpa using h i.castSucc
    obtain ⟨l, hl⟩ := liftBooleanLine line (by simpa using h (Fin.last k))
    refine ⟨q.gate l, fun x i => Fin.lastCases ?_ (fun j => ?_) i⟩
    · rw [Program.eval_gate_last, Program.eval_gate_last]
      rw [show q.eval monotoneRealInterpretation (bit ∘ x) = bit ∘ p.eval Boolean.interpretation x
        from funext (hq x)]
      exact hl x _
    · simpa only [Program.eval_gate_castSucc] using hq x j

/-- **Binary monotone Boolean circuits as monotone real circuits.** For a single-output CSLib
Boolean circuit whose every gate is binary AND or binary OR, there is a monotone real circuit
with the same gate count and threshold $1$ that agrees with its output on every Boolean input. -/
theorem exists_of_and_or {n : ℕ} (c : Circuit Boolean.signature n 1)
    (h : ∀ i, (c.program.lines i).op = .and ∨ (c.program.lines i).op = .or) :
    ∃ d : MonotoneRealCircuit n, d.circuit.size = c.size ∧ d.threshold = 1 ∧
      ∀ x, d x = c.eval Boolean.interpretation x 0 := by
  obtain ⟨p, hp⟩ := liftBooleanProgram c.program h
  let d : MonotoneRealCircuit n := ⟨⟨p, c.outputs⟩, 1⟩
  refine ⟨d, rfl, rfl, fun x => ?_⟩
  have hreal : d.circuit.eval monotoneRealInterpretation (bit ∘ x) 0 =
      bit (c.eval Boolean.interpretation x 0) := by
    cases hw : c.outputs 0 with
    | input i => simp [d, Circuit.eval, hw]
    | gate i => simpa [d, Circuit.eval, hw] using hp x i
  apply Bool.eq_iff_iff.mpr
  rw [d.apply_eq_true_iff x]
  change (1 ≤ d.circuit.eval monotoneRealInterpretation (bit ∘ x) 0) ↔ _
  rw [hreal]
  cases c.eval Boolean.interpretation x 0 <;> simp [bit, not_le_of_gt zero_lt_one]

end MonotoneRealCircuit

end Cslib.Circuits

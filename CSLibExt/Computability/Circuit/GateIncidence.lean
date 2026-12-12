/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Circuit.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.BigOperators

/-!
# Counting circuit inputs and outputs by gate incidence

**Two separate counts.** A gate argument can account for at most one original input. A gate can
account for at most one output label if those labels designate distinct gates. For binary NAND
these observations give $n\le 2s$ and $m\le s$ under the respective incidence assumptions.

In a CSLib circuit, the declared input tuple may have unused coordinates, an output may be an
input wire, and several outputs may select the same wire. We therefore count distinct inputs
actually read by lines and distinct gate wires selected as outputs before imposing the graph
conventions. An output gate need not be a sink, and parallel arguments are allowed.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
Definition 3.5 (printed p. 135), Remark 3.7 (printed pp. 136–137), and Exercise 3.11
(printed p. 156), <https://files.boazbarak.org/introtcs/lnotes_book.pdf> (incidence conventions
and the NAND size bound; the statements for unrestricted signatures are generalizations).
-/

@[expose] public section

namespace Cslib.Circuits

universe u v

variable {σ : Signature.{v}} {n m s : ℕ}

/-- **Inputs read by gates.** An index $i$ belongs to this set when some line takes input wire
$i$ as an argument. This includes lines whose value never reaches a designated output; merely
selecting $i$ as an output does not count as reading it at a gate.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
Definition 3.5 (printed p. 135) and Remark 3.7 (printed pp. 136–137),
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (input incidence; the set is defined
here for arbitrary straight-line signatures). -/
def Program.gateReadInputs (p : Program σ n s) : Set (Fin n) :=
  {i | ∃ (j : Fin s) (a : Fin (σ.Arity (p.lines j).op)), (p.lines j).wires a = .input i}

/-- **Input count from argument positions.** The number of distinct original inputs read by a
program is bounded by the sum of its gate arities. Repeating a wire does not increase the
left-hand count.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
Remark 3.7 (printed pp. 136–137) and Exercise 3.11 (printed p. 156),
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (the input count for bounded fan-in;
the sum for arbitrary arities is a generalization). -/
theorem Program.ncard_gateReadInputs_le (p : Program σ n s) :
    p.gateReadInputs.ncard ≤ ∑ j, σ.Arity (p.lines j).op := by
  let Slot := Σ j : Fin s, Fin (σ.Arity (p.lines j).op)
  let wire (q : Slot) : Wire n s := (p.lines q.1).wires q.2
  have sub : Wire.input '' p.gateReadInputs ⊆ wire '' Set.univ := by
    rintro _ ⟨i, ⟨j, a, h⟩, rfl⟩
    exact ⟨⟨j, a⟩, Set.mem_univ _, h⟩
  calc
    _ = (Wire.input '' p.gateReadInputs : Set (Wire n s)).ncard :=
      (Set.ncard_image_of_injective _ (f := Wire.input (gateCount := s))
        (fun _ _ h => Wire.input.inj h)).symm
    _ ≤ (wire '' Set.univ).ncard := Set.ncard_le_ncard sub
    _ ≤ (Set.univ : Set Slot).ncard := Set.ncard_image_le
    _ = _ := by simp [Slot]

/-- **Counting selected gate wires.** Among the wires selected as outputs, the number of
distinct gate wires is at most the gate count $s$. Direct input outputs are excluded from this
count, and repeated selections are counted once.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
Definition 3.5 (printed p. 135) and Exercise 3.11 (printed p. 156),
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (output labels on distinct gates;
counting only the gate-backed part adapts this to unrestricted output wiring). -/
theorem Circuit.ncard_gateOutputWires_le (c : Circuit σ n m) :
    (Set.range c.outputs ∩ Set.range Wire.gate).ncard ≤ c.size := by
  calc
    _ ≤ (Set.range (Wire.gate : Fin c.size → Wire n c.size)).ncard :=
      Set.ncard_le_ncard Set.inter_subset_right
    _ = _ := by
      rw [Set.ncard_range_of_injective (f := Wire.gate) (fun _ _ h => Wire.gate.inj h),
        Nat.card_fin]

/-- **Inputs sufficient for evaluation.** The output tuple depends only on inputs read by gates
and inputs selected directly as outputs. This need not be a minimal set of coordinates.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
Definition 3.5 (printed p. 135) and Remark 3.7 (printed pp. 136–137),
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (input-incidence motivation; this
semantic consequence allows direct outputs and arbitrary interpretations). -/
theorem Circuit.dependsOn_gateReadInputs_union_direct (c : Circuit σ n m) {U : Type u}
    (I : Interpretation σ U) :
    DependsOn (c.eval I) (c.program.gateReadInputs ∪ Wire.input ⁻¹' Set.range c.outputs) := by
  intro x y agree
  have gates : c.program.eval I x = c.program.eval I y := by
    apply c.program.eq_eval_of_forall_lines_eval
    intro j
    rw [← c.program.lines_eval I x j]
    unfold Line.eval
    congr 1
    funext a
    simp only [Function.comp_apply]
    cases h : (c.program.lines j).wires a with
    | input i => exact (agree i (Or.inl ⟨j, a, h⟩)).symm
    | gate i => rfl
  funext j
  change Wire.elim x (c.program.eval I x) (c.outputs j) =
    Wire.elim y (c.program.eval I y) (c.outputs j)
  cases h : c.outputs j with
  | input i => exact agree i (Or.inr ⟨j, h⟩)
  | gate i => exact congrFun gates i

local notation "Nand" => (Signature.mk Unit (fun _ => 2))

/-- **Arity bounds for graph-style NAND circuits.** Suppose every input feeds a gate, no output
is a bare input, and distinct output positions select distinct wires. For $s$ gates, $n$ inputs
and $m$ outputs, one has both $n\le 2s$ and $m\le s$. The printed minimum bound follows as
$\min(n,2m)\le 2s$, with no rounding of $n/2$.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
Exercise 3.11 (printed p. 156), Definition 3.5 (printed p. 135), and Remark 3.7
(printed pp. 136–137), <https://files.boazbarak.org/introtcs/lnotes_book.pdf> (minimum bound
and graph conventions; the two component inequalities are kept explicitly here). -/
theorem Circuit.nand_input_output_size (c : Circuit Nand n m)
    (hread : ∀ i, i ∈ c.program.gateReadInputs)
    (hgate : ∀ j, ∃ g, c.outputs j = .gate g) (hdistinct : Function.Injective c.outputs) :
    n ≤ 2 * c.size ∧ m ≤ c.size ∧ min n (2 * m) ≤ 2 * c.size := by
  have hall : c.program.gateReadInputs = Set.univ := Set.eq_univ_of_forall hread
  have hin : n ≤ 2 * c.size := by
    simpa [hall, Nat.mul_comm] using c.program.ncard_gateReadInputs_le
  have sub : Set.range c.outputs ⊆ Set.range Wire.gate := by
    rintro _ ⟨j, rfl⟩
    obtain ⟨g, hg⟩ := hgate j
    exact ⟨g, hg.symm⟩
  have hout : m ≤ c.size := by
    simpa only [Set.inter_eq_left.mpr sub, Set.ncard_range_of_injective hdistinct, Nat.card_fin]
      using c.ncard_gateOutputWires_le
  exact ⟨hin, hout, (min_le_left ..).trans hin⟩

end Cslib.Circuits

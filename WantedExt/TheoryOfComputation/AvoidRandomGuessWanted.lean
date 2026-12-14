/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Circuit.RandomGuess
public import CSLibExt.Computability.Complexity.FZPP
public import WantedExt.TheoryOfComputation.RangeAvoidanceWanted

/-!
# Avoid is solved by a random guess with probability 1/2 and lies in FZPP^NP

A uniformly random `m`-bit string avoids the range of a circuit with `n < m` inputs with
probability at least `1/2` (`Cslib.RangeAvoidanceWanted.random_guess_avoids`). Hence Avoid is
solved by the zero-error algorithm that samples a string, asks an `NP` oracle whether it lies in
the range of the circuit, and outputs it when it does not: Avoid lies in `FZPP^NP`
(`avoid_mem_FZPPWithNPOracle`).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.RangeAvoidanceWanted

open Cslib.Circuits Cslib.SearchProblemsWanted
open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory

variable {σ : Signature.{0}}

/- Every circuit satisfies the unrestricted class condition: each output is computed by the
circuit that keeps only that output. So the solutions of Avoid are the strings outside the range
of valid instances. -/
theorem outputsIn_univ (ι : Interpretation σ Bool) {n m : ℕ} (C : Circuit σ n m) :
    OutputsIn ι (fun _ _ => Set.univ) C :=
  fun j => ⟨C.comapOutputs (fun _ : Fin 1 => j), Set.mem_univ _, fun x => by
    funext i
    simp [Circuit.eval_comapOutputs]⟩

/- The shape of an encoded Avoid instance: `false^m` for an instance with `n < m` inputs and `m`
outputs, and `none` for a malformed string or an instance without positive stretch. -/
@[nolint docBlame]
noncomputable def avoidInstanceShape [BitstringEncoding (AvoidInstance σ)] (s : List Bool) :
    Option (List Bool) :=
  (bitDecode (α := AvoidInstance σ) s).bind fun I =>
    if I.n < I.m then some (List.replicate I.m false) else none

/-- **The range query of Avoid.** The decision problem asking, of the encoding of a pair `(s, y)`,
whether `s` encodes an Avoid instance `C` and the bitstring `y` is an output of `C`: some input `x`
has `C(x) = y`, with the coordinates of `C(x)` listed in increasing order. Malformed strings are
rejected. Under a circuit encoding in which circuits can be decoded and evaluated in polynomial
time, it is in `NP`, with `x` as the witness.

Source: [R. Kleinberg, O. Korten, D. Mitropolsky and C. Papadimitriou, *Total Functions in the
Polynomial Hierarchy* (proof of Theorem 7, p. 44:9: the algorithm queries an NP oracle whether
some input x has C(x) = y_i)][kleinberg2021total]; [S. Ghentiyala, Z. Li and
N. Stephens-Davidowitz, *Range avoidance, Arthur-Merlin, and TFNP* (Section 1.1, footnote 2, p. 4:
"use the NP oracle to check if it is in the image of the circuit")][ghentiyala2025range]. -/
noncomputable def avoidImage (ι : Interpretation σ Bool) [BitstringEncoding (AvoidInstance σ)] :
    DecisionProblem := by
  classical
  exact fun z =>
    match bitDecode (α := List Bool × List Bool) z with
    | none => false
    | some (s, y) =>
      match bitDecode (α := AvoidInstance σ) s with
      | none => false
      | some I => decide (∃ x : Fin I.n → Bool, List.ofFn (I.circuit.eval ι x) = y)

/-- **Avoid is solved by a random guess with probability 1/2 and lies in `FZPP^NP`.** Fix a gate
basis with a Boolean interpretation and a bitstring encoding of circuits under which the shape of
an encoded instance (`false^m` for a valid instance with `n < m`) is computable in polynomial time,
which also bounds `m` polynomially in the length of the encoding, and under which the range query
`avoidImage` is in `NP`. Then Avoid is in `FZPP^NP`: the algorithm samples `y ∈ {0,1}^m`, asks the
oracle whether some `x` has `C(x) = y`, and outputs `y` when the answer is no. A random `y` is a
solution with probability at least `1/2` (`random_guess_avoids`), and every output is a
solution.

Both hypotheses hold for the standard encodings of circuits, where a circuit lists its gates and
its output wires and is evaluated gate by gate in polynomial time; no such encoding is formalized
here, so they are not certified for a concrete encoding. Main's definition of Avoid leaves the
encoding as a parameter, without an efficiency assumption, so the statement asks for them.

Source: [R. Kleinberg, O. Korten, D. Mitropolsky and C. Papadimitriou, *Total Functions in the
Polynomial Hierarchy* (Theorem 7 and its proof, p. 44:9, for α-Empty)][kleinberg2021total];
[S. Ghentiyala, Z. Li and N. Stephens-Davidowitz, *Range avoidance, Arthur-Merlin, and TFNP*
(Section 1.1, p. 4, and footnote 2)][ghentiyala2025range]; the efficiency hypotheses on the encoding
are the reading here. -/
public theorem_wanted avoid_mem_FZPPWithNPOracle (ι : Interpretation σ Bool)
    [BitstringEncoding (AvoidInstance σ)]
    (hshape : IsPolyTime (avoidInstanceShape (σ := σ)))
    (himage : avoidImage ι ∈ NP) :
    avoid ι ∈ FZPPWithNPOracle

end Cslib.RangeAvoidanceWanted

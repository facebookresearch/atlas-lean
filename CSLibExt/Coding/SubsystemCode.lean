/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.PauliGroup
public import CSLibExt.Coding.QuantumCodeDistance
public import CSLibExt.TheoryOfComputation.StabilizerGroup
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Subsystem codes

In operator quantum error correction the code space `C` of a quantum system factors as
`C = A ⊗ B`, and information is stored in the subsystem `A` only. Noise is *correctable on `A`*
when one recovery channel undoes it up to a change of the state of `B`
(`IsCorrectableOnSubsystem`). Here the factorization is given by an isometry `V` from the
coordinate space of `A ⊗ B` onto `C`.

In Poulin's stabilizer formalism, a subsystem code on `n` qubits is given by `s` stabilizer
generators, `r` pairs of gauge operators and `k` pairs of logical operators in the `n`-qubit
Pauli group (`StabilizerSubsystemCode`, `StabilizerSubsystemCode.IsValid`). The stabilizer
generators generate the stabilizer group `S`; together with `i` and the gauge pairs they generate
the gauge group `G`. The normalizer `N(S)` is the subgroup of Pauli elements that commute with
every element of `S`, and the distance is the least weight of an element of `N(S)` outside `G`.
`shorGaugeCode` is the version of Shor's nine-qubit code with four gauge qubits.

Poulin chooses `2n` virtual Pauli operators `X'_j`, `Z'_j` with the commutation relations of
single-qubit Pauli operators and sets `S_j = Z'_j` for `j ≤ s`. The remaining `X'_j` with
`j ≤ s` enter neither `G` nor `L`, so `StabilizerSubsystemCode` does not record them.

## Sources

* D. Poulin, *Stabilizer formalism for operator quantum error correction*, Phys. Rev. Lett. 95
  (2005), 230504, read in arXiv:quant-ph/0508131v4 (page numbers of that version): the summary
  of operator quantum error correction and equation (1), p. 1; the construction of the gauge
  group `G` and the logical group `L`, equations (2)–(3), p. 2; the distance and the parameters
  `[[n, k, r, d]]`, p. 3; Table II and the `[[9, 1, 4, 3]]` code, p. 4.
* M. A. Nielsen and D. Poulin, *Algebraic and information-theoretic conditions for operator
  quantum error correction*, Phys. Rev. A 75 (2007), 064304, read in arXiv:quant-ph/0506069v1:
  the definition of an `E`-correcting subsystem, p. 1.
-/

@[expose] public section

open scoped Matrix Kronecker ComplexOrder

namespace Cslib.CodingTheory.SubsystemCode

open Cslib.CodingTheory Cslib.CodingTheory.QuantumCode Cslib.StabilizerGroupWanted

/-- **Noise correctable on a subsystem.** Let `V : Matrix m (α × β) ℂ` map the coordinate space of
`A ⊗ B` (basis indexed by `α × β`) into the state space of a quantum system (basis indexed by
`m`); when `V` is an isometry, its range is the code space `C = A ⊗ B`, and a pair of states
`ρ_A`, `ρ_B` is encoded as `V (ρ_A ⊗ ρ_B) Vᴴ`. Noise with Kraus operators `E a` is *correctable on
`A`* if there are finitely many matrices `R j` with `∑ j, (R j)ᴴ * R j = 1` (the Kraus operators of
a recovery channel `𝓡`) such that for all density matrices `ρ_A` on `A` and `ρ_B` on `B`
(positive semidefinite, trace `1`) there is a density matrix `ρ_B'` on `B` with
`𝓡 (∑ a, E a (V (ρ_A ⊗ ρ_B) Vᴴ) (E a)ᴴ) = V (ρ_A ⊗ ρ_B') Vᴴ`. Here `ρ_A ⊗ ρ_B` is the
Kronecker product `ρ_A ⊗ₖ ρ_B`.

Source: D. Poulin, *Stabilizer formalism for operator quantum error correction*, Phys. Rev.
Lett. 95 (2005), 230504, read in arXiv:quant-ph/0508131v4, p. 1 ("correctable on subsystem
`A`": `R ∘ E(ρ_A ⊗ ρ_B) = ρ_A ⊗ ρ_B'`); M. A. Nielsen and D. Poulin, Phys. Rev. A 75 (2007),
064304, read in arXiv:quant-ph/0506069v1, p. 1 (an `E`-correcting subsystem). -/
def IsCorrectableOnSubsystem {m α β ι : Type*} [Fintype m] [DecidableEq m] [Fintype α]
    [Fintype β] [Fintype ι] (V : Matrix m (α × β) ℂ) (E : ι → Matrix m m ℂ) : Prop :=
  ∃ (N : ℕ) (R : Fin N → Matrix m m ℂ), ∑ j, (R j)ᴴ * R j = 1 ∧
    ∀ (ρA : Matrix α α ℂ) (ρB : Matrix β β ℂ), ρA.PosSemidef → ρA.trace = 1 →
      ρB.PosSemidef → ρB.trace = 1 →
      ∃ ρB' : Matrix β β ℂ, ρB'.PosSemidef ∧ ρB'.trace = 1 ∧
        ∑ j, ∑ a, R j * (E a * (V * (ρA ⊗ₖ ρB) * Vᴴ) * (E a)ᴴ) * (R j)ᴴ =
          V * (ρA ⊗ₖ ρB') * Vᴴ

/-- **Data of a stabilizer subsystem code.** On `n` qubits: `s` stabilizer generators `S_j`,
`r` pairs of gauge operators `g_j^x`, `g_j^z` (which are to act as `X` and `Z` on `r` virtual
gauge qubits), and `k` pairs of logical operators `X̄_j`, `Z̄_j` (which are to act as `X` and `Z`
on `k` virtual logical qubits), all in the `n`-qubit Pauli group. The conditions they must meet
are `StabilizerSubsystemCode.IsValid`. Indices start at `0`.

Source: D. Poulin, *Stabilizer formalism for operator quantum error correction*, Phys. Rev.
Lett. 95 (2005), 230504, read in arXiv:quant-ph/0508131v4, p. 2 (the `n` virtual qubits split
into `s` stabilizer qubits, `r` gauge qubits and `k` logical qubits; the operators `S_j`,
`g_j^x`, `g_j^z`, `X̄_j` and `Z̄_j`). -/
structure StabilizerSubsystemCode (n : ℕ) where
  /-- The number `s` of stabilizer generators. -/
  s : ℕ
  /-- The number `r` of gauge qubits. -/
  r : ℕ
  /-- The number `k` of logical qubits. -/
  k : ℕ
  /-- The stabilizer generators `S_j`. -/
  stab : Fin s → PauliGroup n
  /-- The gauge operators `g_j^x`, acting as `X` on the `j`-th gauge qubit. -/
  gaugeX : Fin r → PauliGroup n
  /-- The gauge operators `g_j^z`, acting as `Z` on the `j`-th gauge qubit. -/
  gaugeZ : Fin r → PauliGroup n
  /-- The logical operators `X̄_j`, acting as `X` on the `j`-th logical qubit. -/
  logicalX : Fin k → PauliGroup n
  /-- The logical operators `Z̄_j`, acting as `Z` on the `j`-th logical qubit. -/
  logicalZ : Fin k → PauliGroup n

namespace StabilizerSubsystemCode

variable {n : ℕ} (C : StabilizerSubsystemCode n)

/-- **Stabilizer group of a subsystem code.** The subgroup `S` of the `n`-qubit Pauli group
generated by the stabilizer generators `S_j`.

Source: D. Poulin, *Stabilizer formalism for operator quantum error correction*, Phys. Rev.
Lett. 95 (2005), 230504, read in arXiv:quant-ph/0508131v4, p. 2 (`S = ⟨S_1, …, S_s⟩`). -/
def stabilizer : Subgroup (PauliGroup n) :=
  Subgroup.closure (Set.range C.stab)

/-- **Gauge group of a subsystem code.** The subgroup `G` of the `n`-qubit Pauli group generated
by `i` (the element `⟨1, 0, 0⟩`, whose matrix is `Complex.I • 1`), the stabilizer generators
`S_j`, and the gauge operators `g_j^x` and `g_j^z`.

Source: D. Poulin, *Stabilizer formalism for operator quantum error correction*, Phys. Rev.
Lett. 95 (2005), 230504, read in arXiv:quant-ph/0508131v4, p. 2
(`G = ⟨i, S_1, …, S_s, X'_{s+1}, Z'_{s+1}, …, X'_{s+r}, Z'_{s+r}⟩`, the gauge operators being
`g_j^x = X'_{s+j}` and `g_j^z = Z'_{s+j}`). -/
def gaugeGroup : Subgroup (PauliGroup n) :=
  Subgroup.closure (({(⟨1, 0, 0⟩ : PauliGroup n)} : Set (PauliGroup n)) ∪ Set.range C.stab ∪
    Set.range C.gaugeX ∪ Set.range C.gaugeZ)

/-- **Logical operators of a subsystem code.** The subgroup of the `n`-qubit Pauli group
generated by the logical operators `X̄_j` and `Z̄_j`: the representation on the `n` qubits that
Poulin also denotes by `L`.

Source: D. Poulin, *Stabilizer formalism for operator quantum error correction*, Phys. Rev.
Lett. 95 (2005), 230504, read in arXiv:quant-ph/0508131v4, p. 2
(`L ≃ ⟨X'_{s+r+1}, Z'_{s+r+1}, …, X'_n, Z'_n⟩`, "we will henceforth use `L` to denote the
quotient group `N(S)/G` and its representation on `H` given above"). -/
def logicalGroup : Subgroup (PauliGroup n) :=
  Subgroup.closure (Set.range C.logicalX ∪ Set.range C.logicalZ)

/-- **Normalizer of the stabilizer.** The subgroup `N(S)` of Pauli elements that commute with
every element of the stabilizer group `S`, that is, the centralizer of `S`.

Source: D. Poulin, *Stabilizer formalism for operator quantum error correction*, Phys. Rev.
Lett. 95 (2005), 230504, read in arXiv:quant-ph/0508131v4, p. 2 ("The normalizer of `S`,
denoted `N(S)`, is the subgroup of `P_n` that commutes with every element of `S`."). -/
def normalizer : Subgroup (PauliGroup n) :=
  Subgroup.centralizer (C.stabilizer : Set (PauliGroup n))

/-- **Stabilizer subsystem code.** The data `C` form an `[[n, k, r, d]]` subsystem code when:
* `s + r + k = n`;
* the stabilizer group `S` is a stabilizer group (abelian, without `-I`; `IsStabilizerGroup`)
  and the binary vectors of its generators `S_j` are linearly independent over `ZMod 2`;
* the gauge and logical operators lie in the normalizer `N(S)`;
* the gauge and logical operators obey the commutation relations of the single-qubit `X` and `Z`
  on `r + k` distinct qubits: with `ω` the symplectic form of the binary vectors
  (`PauliGroup.symplecticForm`, which is `0` exactly for commuting elements),
  `ω(g_i^x, g_j^z) = ω(X̄_i, Z̄_j) = 1` if `i = j` and `0` otherwise, and `ω` vanishes on every
  other pair of these operators.

Source: D. Poulin, *Stabilizer formalism for operator quantum error correction*, Phys. Rev.
Lett. 95 (2005), 230504, read in arXiv:quant-ph/0508131v4, p. 2 (the virtual qubits "obey the
same commutation relations", the stabilizer "an Abelian subgroup of `P_n` that does not contain
`-1`" with "independent commuting" generators, `s + r + k = n`). -/
def IsValid : Prop :=
  C.s + C.r + C.k = n ∧
    IsStabilizerGroup C.stabilizer ∧
    LinearIndependent (ZMod 2) (fun j => (C.stab j).vec) ∧
    (∀ j, C.gaugeX j ∈ C.normalizer ∧ C.gaugeZ j ∈ C.normalizer) ∧
    (∀ j, C.logicalX j ∈ C.normalizer ∧ C.logicalZ j ∈ C.normalizer) ∧
    (∀ i j, PauliGroup.symplecticForm n (C.gaugeX i).vec (C.gaugeZ j).vec =
      if i = j then 1 else 0) ∧
    (∀ i j, PauliGroup.symplecticForm n (C.gaugeX i).vec (C.gaugeX j).vec = 0) ∧
    (∀ i j, PauliGroup.symplecticForm n (C.gaugeZ i).vec (C.gaugeZ j).vec = 0) ∧
    (∀ i j, PauliGroup.symplecticForm n (C.logicalX i).vec (C.logicalZ j).vec =
      if i = j then 1 else 0) ∧
    (∀ i j, PauliGroup.symplecticForm n (C.logicalX i).vec (C.logicalX j).vec = 0) ∧
    (∀ i j, PauliGroup.symplecticForm n (C.logicalZ i).vec (C.logicalZ j).vec = 0) ∧
    (∀ i j, PauliGroup.symplecticForm n (C.gaugeX i).vec (C.logicalX j).vec = 0 ∧
      PauliGroup.symplecticForm n (C.gaugeX i).vec (C.logicalZ j).vec = 0 ∧
      PauliGroup.symplecticForm n (C.gaugeZ i).vec (C.logicalX j).vec = 0 ∧
      PauliGroup.symplecticForm n (C.gaugeZ i).vec (C.logicalZ j).vec = 0)

/-- **Distance of a subsystem code.** The least weight (`pauliWeight`: the number of qubits on
which it acts nontrivially) of an element of the normalizer `N(S)` that is not in the gauge
group `G`. When every element of `N(S)` lies in `G` the set is empty and the value is `0`, the
value of `sInf` on the empty set of natural numbers.

Source: D. Poulin, *Stabilizer formalism for operator quantum error correction*, Phys. Rev.
Lett. 95 (2005), 230504, read in arXiv:quant-ph/0508131v4, p. 3 ("The distance `d` of a code is
given by the minimal weight of operators in `N(S) − G`"). -/
noncomputable def distance : ℕ :=
  sInf {w | ∃ P ∈ C.normalizer, P ∉ C.gaugeGroup ∧ pauliWeight P.x P.z = w}

end StabilizerSubsystemCode

/-- **Shor's code with four gauge qubits.** The data of Poulin's Table II on nine qubits
(numbered `0, …, 8` here, `1, …, 9` in the source), all with phase `1`:
* stabilizer generators `S_1 = X_1 ⋯ X_6`, `S_2 = X_1 X_2 X_3 X_7 X_8 X_9`,
  `S_3' = Z_1 Z_2 Z_4 Z_5 Z_7 Z_8` and `S_4' = Z_2 Z_3 Z_5 Z_6 Z_8 Z_9`;
* gauge pairs `g_1^x = X_3 X_9`, `g_1^z = Z_2 Z_3`; `g_2^x = X_6 X_9`, `g_2^z = Z_5 Z_6`;
  `g_3^x = X_1 X_7`, `g_3^z = Z_1 Z_2`; `g_4^x = X_4 X_7`, `g_4^z = Z_4 Z_5`;
* logical operators `X̄ = X_1 ⋯ X_9` and `Z̄ = Z_1 ⋯ Z_9`.

Source: D. Poulin, *Stabilizer formalism for operator quantum error correction*, Phys. Rev.
Lett. 95 (2005), 230504, read in arXiv:quant-ph/0508131v4, p. 4, Table II. -/
def shorGaugeCode : StabilizerSubsystemCode 9 where
  s := 4
  r := 4
  k := 1
  stab := ![⟨0, ![1, 1, 1, 1, 1, 1, 0, 0, 0], 0⟩, ⟨0, ![1, 1, 1, 0, 0, 0, 1, 1, 1], 0⟩,
    ⟨0, 0, ![1, 1, 0, 1, 1, 0, 1, 1, 0]⟩, ⟨0, 0, ![0, 1, 1, 0, 1, 1, 0, 1, 1]⟩]
  gaugeX := ![⟨0, ![0, 0, 1, 0, 0, 0, 0, 0, 1], 0⟩, ⟨0, ![0, 0, 0, 0, 0, 1, 0, 0, 1], 0⟩,
    ⟨0, ![1, 0, 0, 0, 0, 0, 1, 0, 0], 0⟩, ⟨0, ![0, 0, 0, 1, 0, 0, 1, 0, 0], 0⟩]
  gaugeZ := ![⟨0, 0, ![0, 1, 1, 0, 0, 0, 0, 0, 0]⟩, ⟨0, 0, ![0, 0, 0, 0, 1, 1, 0, 0, 0]⟩,
    ⟨0, 0, ![1, 1, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨0, 0, ![0, 0, 0, 1, 1, 0, 0, 0, 0]⟩]
  logicalX := ![⟨0, fun _ => 1, 0⟩]
  logicalZ := ![⟨0, 0, fun _ => 1⟩]

end Cslib.CodingTheory.SubsystemCode

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Crypto.Protocols.RankOneConstraintSystem
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Basic.Finite.Defs

/-!
# R1CS satisfiability is NP-complete

R1CS satisfiability over a finite field `F` is the decision problem
`Cslib.Crypto.Protocols.r1csSatDec e` on bitstrings: field elements are written as natural
numbers by a fixed injective encoding `e : F ↪ ℕ`, and a bitstring is accepted exactly when it
decodes to the code of an R1CS structure over `F` with an instance that some witness satisfies.

NP-completeness is split into the two statements that `WantedExt/README.md` ("Splitting an
NP-completeness proof") describes: membership of `r1csSatDec e` in `Cslib.Complexity.NP`, and a
polynomial-time many-one reduction (`Cslib.Complexity.PolyManyOneRed`) to `r1csSatDec e` from
SAT (`Cslib.CookLevin.satDec`), which is already proved NP-complete.
`Cslib.Complexity.NPHard.of_polyManyOneRed` with the proved hardness of SAT turns the reduction
into NP-hardness, and `Cslib.Complexity.NPComplete.mk` combines it with membership into
NP-completeness.

## References

* Abhiram Kothapalli, Srinath Setty, Ioanna Tzialla, "Nova: Recursive Zero-Knowledge Arguments
  from Folding Schemes", CRYPTO (2022), IACR ePrint 2021/370.
* Srinath Setty, "Spartan: Efficient and General-Purpose zkSNARKs without Trusted Setup",
  CRYPTO (2020), IACR ePrint 2019/550.
-/

namespace Cslib.Crypto.Protocols

/-- **R1CS satisfiability belongs to NP.** For every finite field $F$ and every injective
encoding $e : F \hookrightarrow \mathbb{N}$ of its elements, R1CS satisfiability over $F$ (the
decision problem that accepts exactly the bitstrings that decode to the code, written with $e$,
of an R1CS structure over $F$ with an instance $x$ such that some witness $W$ makes $(x, W)$
satisfying) belongs to NP: a yes-instance has a polynomially bounded certificate checkable in
polynomial time.

Kothapalli, Setty and Tzialla call R1CS NP-complete and do not prove it.

Sources:
- Abhiram Kothapalli, Srinath Setty, Ioanna Tzialla, "Nova: Recursive Zero-Knowledge Arguments
  from Folding Schemes", CRYPTO (2022), IACR ePrint 2021/370.
- Srinath Setty, "Spartan: Efficient and General-Purpose zkSNARKs without Trusted Setup",
  CRYPTO (2020), IACR ePrint 2019/550. -/
public theorem_wanted r1csSatDec_mem_NP {F : Type*} [Field F] [Finite F] (e : F ↪ ℕ) :
    r1csSatDec e ∈ Cslib.Complexity.NP

/-- **SAT reduces to R1CS satisfiability.** For every finite field $F$ and every injective
encoding $e : F \hookrightarrow \mathbb{N}$ of its elements, CNF satisfiability (the decision
problem that accepts exactly the bitstrings that encode a satisfiable CNF formula) has a
polynomial-time many-one reduction to R1CS satisfiability over $F$ (the decision problem that
accepts exactly the bitstrings that decode to the code, written with $e$, of an R1CS structure
over $F$ with an instance $x$ such that some witness $W$ makes $(x, W)$ satisfying): the
reduction preserves the decision on every bitstring.

Kothapalli, Setty and Tzialla call R1CS NP-complete and do not prove it.

Sources:
- Abhiram Kothapalli, Srinath Setty, Ioanna Tzialla, "Nova: Recursive Zero-Knowledge Arguments
  from Folding Schemes", CRYPTO (2022), IACR ePrint 2021/370.
- Srinath Setty, "Spartan: Efficient and General-Purpose zkSNARKs without Trusted Setup",
  CRYPTO (2020), IACR ePrint 2019/550. -/
public theorem_wanted satDec_polyManyOneRed_r1csSatDec {F : Type*} [Field F] [Finite F]
    (e : F ↪ ℕ) :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec (r1csSatDec e)

end Cslib.Crypto.Protocols

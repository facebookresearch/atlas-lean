# Gate complexity is invariant under relabelling rows and columns

Use the gate complexity $s(\cdot)$ of [binary linear circuits and gate complexity](binary-linear-circuits-and-gate-complexity.md).

**Theorem.** Let $K$ be a field, $I,I',O,O'$ finite sets, $e:O\to O'$ and $f:I\to I'$ bijections, and $M\in K^{O\times I}$. The matrix $M'\in K^{O'\times I'}$ with $M'_{e(o),f(i)}=M_{o,i}$ has $s(M')=s(M)$.

## Depends on

- [Binary linear circuits and gate complexity](binary-linear-circuits-and-gate-complexity.md)

## Proof depends on

None.

## Proof outline

Relabelling the inputs and the readouts of a circuit for $M$ by $f$ and $e$ gives a circuit with the same gates for $M'$, and the inverse bijections go back.

## Sources

- OpenAI, complete Lean proof [`complexity_reindex`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/FiniteFourier/CircuitReindex.lean#L173-L179). It is part of the proof of `batchedFourierComplexity`, which the repository's [formalization catalogue](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/formalization.yaml#L1331-L1333) and [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ExactFourier.json) check with only the axioms `propext`, `Quot.sound` and `Classical.choice`.

# Over a coherent ring coherence agrees with finite presentation

Over a coherent commutative ring, an $R$-module is coherent if and only if it is finitely presented.

## Proof sketch

One implication holds over every ring by the coherence definition. For the converse choose the finite free right-exact presentation. Its middle free module is coherent; the kernel is the image of the finite first free module and hence is finitely generated. Apply the coherent quotient theorem to the surjection onto $M$.

## Depends on

- [Coherent ring](../../../../GroupTheory/presentations-and-decision-problems/coherence-of-one-relator-groups/coherent-2.md)
- [Coherent modules over a commutative ring](coherent-module.md)
- [Kernel presentation agrees with finite free presentation over a ring](../tensor-tests/kernel-presentation-and-finite-free-ladder.md)

## Proof depends on

- [A coherent module is finitely presented](coherent-module-finite-presentation.md)
- [A finite presentation gives a finite free right-exact ladder](../../finite-presentations-and-tensor-products/finite-presentation-right-exact-free-ladder.md)
- [Finite free modules over a coherent ring are coherent](finite-free-coherence.md)
- [Coherence descends through a surjection with finite kernel](coherent-quotient-finite-kernel.md)

## Sources

- The Stacks Project, *Commutative Algebra*, source commit `4b53ec5fe12449b50e00511aadb90359d0e230b2` — [fixed source](https://github.com/stacks/stacks-project/blob/4b53ec5fe12449b50e00511aadb90359d0e230b2/algebra.tex#L21630), 10.90.4.

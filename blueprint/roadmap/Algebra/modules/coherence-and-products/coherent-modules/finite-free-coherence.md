# Finite free modules over a coherent ring are coherent

If a commutative ring $R$ is coherent, then $R^n$ is coherent for every $n\in\mathbb N$, including $n=0$.

## Proof sketch

The regular module is coherent directly from the ideal definition and its generator $1$. The zero module is coherent. Induct on $n$ using the split short exact sequence $0\to R^n\to R^{n+1}\to R\to0$ and extension closure.

## Depends on

- [Coherent ring](../../../../GroupTheory/presentations-and-decision-problems/coherence-of-one-relator-groups/coherent-2.md)
- [Coherent modules over a commutative ring](coherent-module.md)
- [Free module](../../../../LinearAlgebra/bases-and-dimension/free-module.md)

## Proof depends on

- [Extensions of coherent modules are coherent](coherent-extension.md)

## Sources

- The Stacks Project, *Commutative Algebra*, source commit `4b53ec5fe12449b50e00511aadb90359d0e230b2` — [fixed source](https://github.com/stacks/stacks-project/blob/4b53ec5fe12449b50e00511aadb90359d0e230b2/algebra.tex#L21630), 10.90.4 proof.

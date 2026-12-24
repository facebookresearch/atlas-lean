# Embedding a partial multiplication table in a finite semigroup is undecidable

The input to the finite semigroup embedding problem $\mathrm{EMB}$ is a finite set $A$ and a partial binary
operation $f:A\times A\rightharpoonup A$, given by its defined entries. The answer is yes exactly when
there are a finite set $B\supseteq A$ and a total operation $g:B\times B\to B$ such that

- $g(a,b)=f(a,b)$ whenever $f(a,b)$ is defined, and
- $g(g(x,y),z)=g(x,g(y,z))$ for all $x,y,z\in B$.

The size of $B$ is not part of the input. No algorithm decides $\mathrm{EMB}$.

## Depends on

- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The uniform word problem for finite semigroups is undecidable](../../../GroupTheory/semigroups-and-monoids/algorithmic-problems-for-finite-semigroups/uniform-word-problem-for-finite-semigroups.md)

## Sources

- M. Calautti, S. Greco, C. Molinaro and I. Trubitsyna, *Querying Data Exchange Settings Beyond Positive Queries*, Theory and Practice of Logic Programming 24(2) (2024), 250–278, [authors' version, arXiv:2307.03071v1](https://arxiv.org/abs/2307.03071v1), §4, proof of Theorem 6, p. 10 and footnote 2: statement of EMB and its use as the undecidable starting problem. Their reference for EMB (p. 28) is P. G. Kolaitis, J. Panttaja and W. C. Tan, *The Complexity of Data Exchange*, PODS 2006, pp. 30–39 (not read; unverified).

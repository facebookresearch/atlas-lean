# Constant-depth circuits for fixed first-order sentences

Fix a finite relational vocabulary and a first-order sentence $\Phi$ over it, with quantifiers ranging over the universe. For each input length $N\ge 1$, there is a Boolean circuit with $N$ input bits and one output bit, using AND and OR gates of arbitrary finite fan-in, unary NOT gates, and constants $0$ and $1$. The circuit accepts exactly the length-$N$ relational bit-table encodings $e(\mathcal A)$ of finite nonempty structures satisfying $\Phi$. The number of gates is bounded by a polynomial in $N$, and the number of gates on any input-to-output path is bounded independently of $N$, with both bounds allowed to depend on the vocabulary and $\Phi$. No uniform procedure for constructing the circuits is required: this is the nonuniform $\mathrm{AC}^0$ data-complexity bound.

## Depends on

- [Data, expression, and combined model-checking complexity](model-checking-complexity-measures.md)

## Proof depends on

None.

## Sources

- Leonid Libkin, Elements of Finite Model Theory, Springer (2004), author's copy dated 7 February 2012, Section 6.2, Theorem 6.4 and Corollary 6.5, p. 92, specialized to first-order logic without numerical predicates.

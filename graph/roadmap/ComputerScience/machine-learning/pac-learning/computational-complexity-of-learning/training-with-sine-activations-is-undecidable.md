# Training neural networks with sine activations is undecidable

Let $T_{\sin}$ be the set of encodings of yes-instances of $\mathrm{NN}_{\sin}$-TRAINING. An instance specifies a finite feedforward architecture whose non-input neurons use either the identity or $\sin$, the active edges and non-input neurons, a finite set of rational input-output data points, an arithmetic cost expression, a comparison in $\{=,\le,<\}$, and a rational threshold. The question is whether there exist real weights on the active edges and real biases on the active neurons for which the sum of the costs over the data satisfies the comparison with the threshold. Inactive edges have weight $1$, and inactive non-input neurons have bias $0$.

**Theorem (Hankala, Hannula, Kontinen and Virtema).** The set $T_{\sin}$ is undecidable and belongs to $\Sigma^0_3$.

## Proof

The existential theory of the ordered real field with sine reduces to training, so its $\Sigma^0_1$-hardness under computable many-one reductions implies undecidability of training. The reduction already yields instances with all biases fixed at zero, equality to threshold zero, and sum-of-squares loss. Conversely, training reduces to the same existential theory, so its $\Sigma^0_3$ upper bound transfers to training. This is a membership bound, not a completeness claim for $\Sigma^0_3$.

## Depends on

- [The neural network training problem](neural-network-training-problem.md)
- [The arithmetical class $\Sigma_n$](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Sine network training and existential sine arithmetic are equivalent](sine-training-existential-equivalence.md)
- [Existential sine arithmetic is hard for recursively enumerable sets](existential-sine-arithmetic-sigma-one-hard.md)
- [Existential sine arithmetic lies in the third arithmetical level](existential-sine-arithmetic-sigma-three.md)

## Sources

- Teemu Hankala, Miika Hannula, Juha Kontinen and Jonni Virtema, “Complexity of Neural Network Training and ETR: Extensions with Effectively Continuous Functions,” AAAI 2024, <https://doi.org/10.1609/aaai.v38i11.29118>. Definition 18 (p. 8), Theorem 13 (p. 7), Theorem 23 (pp. 10–13), and Corollary 25 (p. 13) in the [2023 arXiv version](https://arxiv.org/pdf/2305.11833v1).

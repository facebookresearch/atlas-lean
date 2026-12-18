# Undecidability of integer powers

Fix integers $k\ge2$ and $\alpha\ge2$. No algorithm decides, given a $k$-regular sequence over $\mathbb Z$ by a finite linear representation, whether the sequence contains an $\alpha$-power. The exponent is fixed before the input is given. In particular, taking $\alpha=2$ gives undecidability of the existence of a square.

## Proof idea

Given an instance $f$ of the zero-term problem, form the nondecreasing sequence $g$ in the constant-run construction for this $\alpha$. A zero of $f$ produces $\alpha$ equal consecutive terms of $g$: these form an $\alpha$-power whose repeated word has length one. Without a zero, $g$ is strictly increasing, so even the first entries of two adjacent copies of a nonempty word cannot agree. Testing $g$ for an $\alpha$-power would therefore decide whether $f$ has a zero term.

## Depends on

- [Integer powers and squares in a sequence](power-factor.md)
- [$k$-regular sequence](../is-kregular-sequence.md)
- [Linear representations of regular sequences](../has-klinear-representation-2.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of a zero term](zero-term-problem.md)
- [From a zero term to a constant run](zero-to-constant-run.md)

## Sources

- Daniel Krenn and Jeffrey Shallit, [*Decidability and $k$-regular sequences*](https://doi.org/10.1016/j.tcs.2022.01.018), *Theoretical Computer Science* 907 (2022), 34–44; [arXiv:2005.09507v3](https://arxiv.org/abs/2005.09507v3), §1.4 (input representations) and §5, Theorem M and its proof.

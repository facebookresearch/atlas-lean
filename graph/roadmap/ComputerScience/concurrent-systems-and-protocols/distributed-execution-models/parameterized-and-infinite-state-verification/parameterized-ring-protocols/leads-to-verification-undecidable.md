# Leads-to verification for symmetric unidirectional rings is undecidable

The parameterized leads-to verification problem is undecidable even for symmetric unidirectional rings of deterministic, self-disabling processes using constant space per process.

More precisely, no machine halts on every valid input $(M,A,r,q)$ and answers yes exactly when, for every finite size $N>1$, every computation starting in $R_N$ visits $Q_N$ under interleaving without fairness. Here $M$ is the domain size, $A$ is the template's action table, and $r,q$ are the local relations defining the conjunctive predicates $R_N,Q_N$.

## Depends on

- [Symmetric unidirectional ring protocols](symmetric-uni-ring-protocol.md)
- [The leads-to property on symmetric rings](leads-to-property.md)
- [The parameterized leads-to verification problem](parameterized-leads-to-verification.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Convergence for symmetric unidirectional rings is undecidable](convergence-undecidable.md)

## Sources

- Ali Ebnenasir, [*Verification and Synthesis of Symmetric Uni-Rings for Leads-To Properties*](https://theory.stanford.edu/~barrett/fmcad/fmcad2019_proceedings.pdf#page=98), FMCAD 2019, pp. 78–86, §III, Problem III.1, Theorem III.2 and its proof, p. 81. The proof uses convergence, the case $R=\mathrm{true}$.
- Ali Ebnenasir, [*Verification and Synthesis of Symmetric Uni-Rings for Leads-To Properties*](https://arxiv.org/pdf/1905.09726v1), arXiv:1905.09726v1 (2019), Problem 3.1 and Theorem 3.2, pp. 6–7. This version instead cites [Livelock freedom for symmetric unidirectional rings is undecidable](livelock-freedom-undecidable.md) in its proof.

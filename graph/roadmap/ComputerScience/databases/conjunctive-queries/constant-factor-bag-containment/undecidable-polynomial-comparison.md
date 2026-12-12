# Undecidability of the restricted polynomial comparison

Given a polynomial input $(A,P_s,P_b)$ of common monomial degree $d$, no algorithm decides whether the following holds for every valuation $\Xi:\{x_1,\ldots,x_n\}\to\mathbb N$:

$$
A P_s(\Xi)\le \Xi(x_1)^d P_b(\Xi).
$$

## Proof sketch

Appendix B reduces the question whether an integer polynomial has a natural-number zero to the existence of a valuation violating the displayed inequality. The factor $\Xi(x_1)^d$ is on the right; it is not included in $P_b$.

## Depends on

- [Polynomial inputs to the bag-containment reduction](polynomial-input.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Hilbert's tenth problem over the natural numbers is undecidable with nine unknowns](../../../../NumberTheory/diophantine-equations/undecidable-diophantine-problems-over-the-integers/h10-over-n-with-nine-unknowns.md)

## Sources

- Jerzy Marcinkowski and Mateusz Orda, [“Bag Semantics Conjunctive Query Containment. Four Small Steps Towards Undecidability”](https://doi.org/10.1145/3651604), *Proceedings of the ACM on Management of Data* 2(2), article 103 (PODS 2024). Locators refer to [arXiv:2503.18003v1](https://arxiv.org/abs/2503.18003v1), §4.1, Lemma 11, and Appendix B (especially Theorem 6 and Lemma 29).

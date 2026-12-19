# Existence of analytic solutions of algebraic differential equations is undecidable

No algorithm decides whether an algebraic differential equation with integer coefficients has a real analytic solution on [0, ∞), even when the input is restricted to equations with a unique analytic solution near 0.

**Theorem (Denef and Lipshitz).** The following problem is undecidable: given $P \in \mathbb Z[x, y_1, y_2, \ldots, y_n]$, does the algebraic differential equation

$$
P(x, y', y'', \ldots, y^{(n)}) = 0
$$

admit a real analytic solution $y$ on $[0, \infty)$? It remains undecidable when the input is restricted to equations that have a unique analytic solution in a neighborhood of $0$.

## Depends on

- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Nonnegativity, positivity and zeros of one-variable sine expressions are undecidable](../../../real-functions/undecidable-problems-for-elementary-functions/sign-and-zeros-of-one-variable-sine-terms.md)
- [The arctangent satisfies an algebraic differential equation and tends to pi over two](arctangent-algebraic-differential-equation-limit.md)

## Expansion


The reduction starts from a sine expression whose positivity is undecidable and uses an algebraic differential equation for its reciprocal. To avoid putting $\pi$ in the coefficients, Denef and Lipshitz use [the arctangent and its limit at positive infinity](arctangent-algebraic-differential-equation-limit.md). Laczkovich's method for eliminating $\pi$ is an alternative. The full reduction requires the closure steps for the sine expression and its reciprocal, the construction that uses the arctangent limit, and a precise account of the local-uniqueness restriction.

## Sources

- J. Denef and L. Lipshitz, "Decision problems for differential equations", *Journal of Symbolic Logic* 54(3), 1989, pp. 941–950, <https://doi.org/10.2307/2274755>: Theorem 4.1 (cited after the survey below).
- B. Poonen, "Undecidable problems: a sampler", in *Interpreting Gödel: Critical Essays* (J. Kennedy, ed.), Cambridge University Press, 2014, pp. 211–241, <https://doi.org/10.1017/CBO9780511756306.015>; read as arXiv:1204.0299v2, <https://arxiv.org/abs/1204.0299v2>: Section 9.4 ("Differential equations") of that version, with Remark 9.7 on avoiding $\pi$.

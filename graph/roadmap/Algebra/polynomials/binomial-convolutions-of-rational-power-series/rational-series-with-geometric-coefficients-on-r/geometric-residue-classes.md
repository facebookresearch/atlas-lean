# The residue-class form of a rational Pólya series

For a rational power series $S(x)=\sum_{n\ge0}s_nx^n$ over a field $K$, the Pólya condition holds if and only if there are a positive integer $d$, a polynomial $T\in K[x]$ and scalars $\alpha_r\in K$, $\beta_r\in K^\times$ for $0\le r<d$ such that

$$S(x)=T(x)+\sum_{r=0}^{d-1}\frac{\alpha_r x^r}{1-\beta_r x^d}.$$

In terms of coefficients, there is a finite set of exceptions $F\subseteq\mathbb N$ such that whenever $k\ge0$, $0\le r<d$ and $kd+r\notin F$,

$$s_{kd+r}=\alpha_r\beta_r^{\,k}.$$

The polynomial accounts for the exceptions. A residue class may have $\alpha_r=0$, in which case its coefficients eventually vanish. A polynomial series is included by taking all $\alpha_r=0$.

## Depends on

- [The Pólya condition on the coefficients of a rational series](multiplicative-coefficient-group.md)
- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

- [Rational series](../../../../TheoryOfComputation/automata-and-formal-languages/tree-weighted-and-data-automata/weighted-automata-and-rational-series/part-01/rational-series.md): normalize the denominator to have constant term one and use iteration of a proper series.
- [Kleene–Schützenberger theorem](../../../../TheoryOfComputation/automata-and-formal-languages/tree-weighted-and-data-automata/weighted-automata-and-rational-series/part-01/kleene-schutzenberger-theorem.md): obtain recognition over the one-letter alphabet.
- Bell and Smertnig, *Noncommutative rational Pólya series*, arXiv:1906.07271v3, §9, p. 32: the input needed is that a recognizable Pólya series over $K$ admits a weighted automaton over $K$ with at most one nonzero path per word.
- [Repeating a cycle in a unary weighted automaton](repeating-a-cycle-in-a-unary-weighted-automaton.md): use the common step $N!$ for the geometric tails.
- [Polynomial correction for geometric tails](polynomial-correction-for-geometric-tails.md): handle the finite exceptions and the converse.

## Expansion

Formalize the one-letter deduction in Bell–Smertnig, §9, p. 32, which uses their unambiguous recognition theorem and Proposition 5.6. For the two forms in Theorem 1.1 (p. 2), identify the finite exceptional coefficients with the polynomial correction.

Check the unambiguous recognition input and its field hypotheses in Bell–Smertnig before using the forward implication. The cycle argument begins with that automaton.

## Sources

- Pólya–Benzaghou–Bézivin’s theorem, recalled in J. Bell and D. Smertnig, [*Noncommutative rational Pólya series*](https://arxiv.org/pdf/1906.07271v3), arXiv:1906.07271v3 (29 January 2021), §1, Theorem 1.1 and the converse immediately following it, p. 2; reproved in §9, p. 32. Published in *Selecta Mathematica* 27 (2021), article 34.

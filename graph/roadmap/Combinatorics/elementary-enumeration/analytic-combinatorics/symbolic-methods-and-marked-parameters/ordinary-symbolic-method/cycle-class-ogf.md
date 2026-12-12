# Ordinary generating function of an unlabelled cycle class

Let $X$ be a combinatorial class with no size-zero objects and let $F(t)=\sum_{n\ge0}|X_n|t^n$ be its counting series in $\mathbb Q[[t]]$. The cycle construction on such classes is admissible. Its counting series is

$$\sum_{r\ge1}\frac{\varphi(r)}{r}\,\bigl[-\log(1-F(t^r))\bigr],$$

where $\varphi$ is Euler’s totient function. For a series $Y$ with zero constant coefficient, $-\log(1-Y)$ means $\sum_{j\ge1}Y^j/j$, the negative of the formal logarithm of the unit series $1-Y$. The source writes the term as $\log\bigl((1-F(t^r))^{-1}\bigr)$.

**Proof route** (Theorem I.1, p. 30; Appendix A.4, p. 730).

- The counting series of the cycles over $X$ is the bivariate series $C(t,u)$ of [the cycles over a class](cycle-class-series-by-components.md) at $u=1$: [specialising a marked series to size counts](../marked-generating-functions/forgetting-marks.md) is applied with $d=1$ and $\xi$ the length, the mark $u$ counting the length of a cycle.
- The sum over $r$ converges formally, since the $r$-th term has $t$-order at least $r$.

## Depends on

- [Counting sequence of a combinatorial class](counting-sequence.md)
- [Admissible construction on combinatorial classes](admissible-construction.md)
- [Cycle construction for unlabelled classes](cycle-construction.md)
- [Euler’s totient function](../../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/euler-totient.md)
- [Formal logarithm of a series](../../../../../RingTheory/formal-power-series/formal-logarithm-of-a-series.md)

## Proof depends on

- [Bivariate series of the cycles over a class](cycle-class-series-by-components.md)
- [Specialising a marked series to size counts](../marked-generating-functions/forgetting-marks.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [Theorem I.1, p. 27 (the statement of the cycle rule) and p. 30 (its translation, with the proof reserved to Appendix A.4); Appendix A.4, Eq. (10) and the sentence after it, p. 730 (the rule is Eq. (10) at u = 1)](https://ac.cs.princeton.edu/home/AC.pdf), read in the authors' PDF dated 2008-10-03.

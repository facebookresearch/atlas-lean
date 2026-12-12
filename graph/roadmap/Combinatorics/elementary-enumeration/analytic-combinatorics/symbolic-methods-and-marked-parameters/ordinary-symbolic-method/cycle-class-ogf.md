# Ordinary generating function of an unlabelled cycle class

Let $X$ be a combinatorial class with no size-zero objects and let $F(t)=\sum_{n\ge0}|X_n|t^n$ be its counting series in $\mathbb Q[[t]]$. The cycle construction on such classes is admissible. Its counting series is

$$\sum_{r\ge1}\frac{\varphi(r)}{r}\log\!\left((1-F(t^r))^{-1}\right),$$

where $\varphi$ is Euler’s totient function and the logarithm is expanded formally at the unit series.

## Depends on

- [Counting sequence of a combinatorial class](counting-sequence.md)
- [Admissible construction on combinatorial classes](admissible-construction.md)
- [Cycle construction for unlabelled classes](cycle-construction.md)
- [Euler’s totient function](../../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/euler-totient.md)

## Proof depends on

- [Bivariate series of the cycles over a class](cycle-class-series-by-components.md)
- [Specialising a marked series to size counts](../marked-generating-functions/forgetting-marks.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [Theorem I.1, p. 30 (the cycle rule), and Appendix A.4, Eq. (10) and the sentence after it, p. 730 (the rule is Eq. (10) at u = 1)](https://ac.cs.princeton.edu/home/AC.pdf), read in the authors' PDF dated 2008-10-03.

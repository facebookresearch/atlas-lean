# Locally uniform summation of the Weierstrass function

Let $L$ be a complex period pair with lattice $\Lambda$. The sums

$$
\sum_{\lambda\in F}\left(\frac{1}{(z-\lambda)^2}-\frac{1}{\lambda^2}\right)
$$

converge locally uniformly in $z\in\mathbb C$ to $\wp_L(z)$ as $F$ ranges over finite subsets of $\Lambda$ ordered by inclusion. Both the summands and the Weierstrass function use $1/0=0$, including at $z\in\Lambda$.

## Sources

- Mathlib, [`PeriodPair.hasSumLocallyUniformly_weierstrassP`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Elliptic/Weierstrass.lean#L291-L295), `Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass`.
- J. S. Milne, [*Elliptic Curves*](https://www.jmilne.org/math/Books/EC2.pdf#page=93), 2nd ed., World Scientific, 2021, author’s version, Chapter III, Proposition 2.4, p. 88, for the classical convergence away from the poles.

# Kreiss matrix theorem

Let $A$ be a complex square matrix indexed by a finite type with $N$ elements, let $\|\cdot\|$ be the operator norm induced by the Euclidean norm, and let $C$ be a real number.

1. If $\|A^n\| \le C$ for all $n \ge 0$, then every $z \in \mathbb{C}$ with $|z| > 1$ lies in the resolvent set of $A$, and

    $$\|(zI - A)^{-1}\| \le \frac{C}{|z| - 1} .$$

2. Conversely, if every $z \in \mathbb{C}$ with $|z| > 1$ lies in the resolvent set of $A$ with $\|(zI - A)^{-1}\| \le C/(|z| - 1)$, then

    $$\|A^n\| \le e\, C \min\{N, n + 1\} \qquad \text{for all } n \ge 0 .$$

3. If $\|A^n\| \le C$ for all $n \ge 0$ and $\varepsilon > 0$, then every $z$ in the closed $\varepsilon$-[pseudospectrum](pseudospectrum.md) of $A$ satisfies $|z| \le 1+C\varepsilon$. This set includes the eigenvalues of $A$ and the points outside the spectrum where $\|(zI-A)^{-1}\| \ge 1/\varepsilon$.

## Proof depends on

- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../complex-analysis/cauchy-theory/complex-integration-and-cauchy-s-theorem/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md): applied to $w \mapsto (I - wA)^{-1}$, whose power-series coefficients $A^n$ are given by Cauchy integrals.

## Sources

- L. N. Trefethen, *Finite Difference and Spectral Methods for Ordinary and Partial Differential Equations*, unpublished text, 1996, available from the author's web page, Section 4.5, "Resolvents, pseudospectra, and the Kreiss matrix theorem": the definition of pseudospectra and the Kreiss matrix theorem, (4.5.6)–(4.5.9), with the remarks on families of matrices and on the dimension-dependent constant. <https://people.maths.ox.ac.uk/trefethen/pdetext.html>

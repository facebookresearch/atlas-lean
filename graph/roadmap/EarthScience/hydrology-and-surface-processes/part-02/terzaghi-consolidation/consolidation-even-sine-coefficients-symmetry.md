# Symmetry of initial pore pressure and vanishing even sine coefficients

Let $H > 0$ be the drainage path and let $f \in L^2((0, 2H), dz)$ be real-valued.
For $n = 1, 2, \ldots$, let $e_n(z) = H^{-1/2} \sin(n \pi z / (2H))$ be the
double-drainage orthonormal sine basis of $L^2((0, 2H), dz)$ and write
$a_n(f) = \int_0^{2H} f(z) e_n(z)\,dz$.

Then $f(z) = f(2H - z)$ for almost every $z \in (0, 2H)$ if and only if

$$
a_{2k}(f) = 0 \qquad \text{for every integer } k \ge 1.
$$

Indeed, $e_n(2H - z) = (-1)^{n-1} e_n(z)$, so reflecting $f$ across $z = H$ fixes
every odd-indexed coefficient and negates every even-indexed coefficient. Because
$(e_n)$ is an orthonormal basis, $f$ agrees with its reflection almost everywhere
exactly when every even-indexed coefficient vanishes.

## Depends on

- [Spectral solution and initial trace for consolidation](spectral-consolidation-solution.md): the double-drainage sine basis and coefficients.
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): almost-everywhere symmetry of $f$.

## Proof depends on

- [Change of variables on the line](../../../../Analysis/real-functions/integration/change-of-variables-on-an-interval.md): reflection $z \mapsto 2H - z$.

## Sources

- Derived here from the double-drainage orthonormal sine expansion in [Verruijt, *Soil Mechanics*](https://geo.verruijt.net/software/SoilMechBook2012.pdf#page=102), §16.1, p. 102.

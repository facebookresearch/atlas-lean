# Origin normalization of the entire free radial solution

Fix an integer $\ell\ge0$. For the reduced free radial equation $-u''+\ell(\ell+1)u/r^2=zu$ on $r>0$, use the spherical Bessel function $j_\ell$ of the entire solution pair, and put $F_\ell(z,r)=k^{-\ell}rj_\ell(kr)$ with $k^2=z$, using its entire extension at $z=0$. For fixed $z\in\mathbb C$, as $r\downarrow0$ this solution satisfies

$$F_\ell(z,r)=\frac{2^\ell\ell!}{(2\ell+1)!}\,r^{\ell+1}\bigl(1+O(r^2)\bigr).$$

It is square integrable near zero in the reduced radial measure $dr$ and satisfies the origin condition of the full-space radial realization when one is required: for $\ell=0$, $\lim_{r\downarrow0}(F_0-r\partial_rF_0)=0$. This is an endpoint statement, not a normalizing integral over the whole half-line.

## Depends on

- [An entire solution pair for the free radial equation](an-entire-solution-pair-for-the-free-radial-equation.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [An entire solution pair for the free radial equation](an-entire-solution-pair-for-the-free-radial-equation.md): use the energy-normalized first-kind solution, not the unscaled ball profile $j_\ell(kr)$. The additional $r$ is the change from an ordinary radial factor to the reduced radial variable.
- [Termwise differentiation of locally normally convergent holomorphic series](../../../sequences-and-series/convergence/sequences-and-series-of-functions/normal-convergence-of-series-of-functions/has-deriv-at-tsum.md): the first surviving term of $D_w^\ell(\sin(w)/w)$ has coefficient $(-1)^\ell 2^\ell\ell!/(2\ell+1)!$. For $\ell=0$ the first-kind solution is $\sin(kr)/k$ with value $r$ at zero energy, so the origin condition follows directly.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=279), 2nd ed., AMS Graduate Studies in Mathematics 157, §10.4, first line of (10.57) and the endpoint assertion following it, p. 267; the reduced spatial measure and origin condition are (10.49)–(10.51), p. 266.

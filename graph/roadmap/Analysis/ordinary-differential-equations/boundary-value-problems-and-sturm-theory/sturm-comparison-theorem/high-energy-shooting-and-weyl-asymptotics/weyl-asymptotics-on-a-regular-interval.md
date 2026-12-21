# Weyl asymptotics for a regular separated Sturm–Liouville operator

Let $a<b$ be finite. Suppose $p\in C^1[a,b]$, $q,r\in C[a,b]$ are real with $p,r>0$ and $pr\in C^1[a,b]$. Impose fixed real separated boundary conditions on $-(pu^{\prime})^{\prime}+qu=Eru$: at each endpoint require $\cos\eta\,u-\sin\eta\,pu^{\prime}=0$ for its chosen angle $\eta$. Call $E$ an eigenvalue when the equation has a nonzero $C^2[a,b]$ solution satisfying both endpoint conditions. List these values in increasing order as $E_0<E_1<\cdots$. Put $\ell=\int_a^b\sqrt{r(t)/p(t)}\,dt$. Then

$$E_n=\frac{\pi^2}{\ell^2}\,n^2+O(n)\qquad(n\to\infty).$$

Thus the discrepancy from the displayed quadratic term is bounded by a constant times $n$ for sufficiently large $n$. No coefficient of a term linear in $n$ is specified, and no positivity of the first few eigenvalues is needed.

## Depends on

- [Regular Sturm–Liouville operator with separated boundary conditions](../../sturm-liouville-dirichlet-problem/regular-sturm-liouville-spectral-theory/separated-boundary-operator.md)
- [Regular Sturm–Liouville equation](../../sturm-liouville-dirichlet-problem/regular-sturm-liouville-spectral-theory/regular-equation.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Terminal phase at the ordered shooting eigenvalues](../../../../numerical-analysis/discretization-of-differential-equations/numerical-boundary-value-problems/phase-shooting-and-interior-zeros/terminal-phase-at-ordered-eigenvalues.md)
- [Spectral theorem for regular Sturm–Liouville problems](../../sturm-liouville-dirichlet-problem/regular-sturm-liouville-spectral-theory/eigenfunction-basis.md)
- [High-energy phase estimates for left and right shooting](high-energy-phases-from-the-two-endpoints.md): at $x=b$, apply the estimate to the left shot at each sufficiently large $E_n$. The endpoint phase identity $\theta_a(E_n,b)=\beta+n\pi$ gives $\sqrt{E_n}\,\ell=n\pi+O(1)$. Since $\ell>0$, squaring introduces at most an $O(n)$ remainder.

## Related topics

- [Dirichlet eigenvalues of $-y'' = \lambda y$ on $(0, \pi)$](../../dirichlet-eigenvalues-eq-nat-sq.md): the free problem on (0,π) has exact integer-square spectrum for Dirichlet conditions; this is the unweighted example, not the general coefficient formula.
- [Weyl's eigenvalue counting law with sharp Hörmander remainder](../../../../operator-theory/semiclassical-analysis/sharp-weyl-eigenvalue-counting-law.md): the counting law there is for a smooth compact manifold without boundary, rather than a regular weighted interval with separated endpoints.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=183), author-hosted preliminary version, AMS Graduate Studies in Mathematics 140, §5.5, Theorem 5.25, p. 173, (5.108); ordering and left terminal phase in (5.92) and Theorem 5.17, p. 169, with the separated boundary lines in (5.55), p. 156. See also Theorem 5.11, p. 160, for discreteness and absence of finite accumulation.

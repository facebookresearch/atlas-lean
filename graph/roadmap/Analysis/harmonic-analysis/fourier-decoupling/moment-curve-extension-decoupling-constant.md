# Moment-curve extension decoupling constant

Let $n\ge2$ be an integer, $2\le p<\infty$, and $0<\delta\le1$ with $\delta^{-1}$ an integer. Use the extension operator and weighted norm defined in [Extension operator for the moment curve](moment-curve-extension-operator.md). Set

$$
\mathcal P_\delta([0,1])
=\{[j\delta,(j+1)\delta]:j=0,\ldots,\delta^{-1}-1\}.
$$

Let $V_{p,n}(\delta)$, abbreviated $V_p(\delta)$ when $n$ is fixed, be the smallest constant for which

$$
\|E_{[0,1]}^{(n)}g\|_{L^p(w_B)}
\le V_{p,n}(\delta)
\left(\sum_{J\in\mathcal P_\delta([0,1])}
\|E_J^{(n)}g\|_{L^p(w_B)}^2\right)^{1/2}
$$

for every ball $B\subset\mathbb R^n$ of radius $\delta^{-n}$ and every complex-valued $g\in L^1([0,1])$.

## Depends on

- [Extension operator for the moment curve](moment-curve-extension-operator.md)
- [The $\ell^2$ decoupling constant for a frequency neighborhood](l2-decoupling-constant.md)

## Proof depends on

None.

## Sources

- J. Bourgain, C. Demeter, and L. Guth, *Proof of the main conjecture in Vinogradov's Mean Value Theorem for degrees higher than three*, Ann. of Math. 184(2) (2016), 633–682, Section 1 and Section 7, definition of $V_{p,n}(\delta)$ preceding Lemma 7.3, [DOI: 10.4007/annals.2016.184.2.7](https://doi.org/10.4007/annals.2016.184.2.7).

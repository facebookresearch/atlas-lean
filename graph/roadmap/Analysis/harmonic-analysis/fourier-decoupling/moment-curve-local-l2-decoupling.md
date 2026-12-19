# Local L² decoupling for a moment-curve interval

**Lemma (Bourgain–Demeter–Guth, equation (22)).** Let $n\ge2$ be an integer, $R>0$, $B'\subset\mathbb R^n$ a ball of radius $R$, and $g\in L^1([0,1])$ complex valued. Let $\mathcal D$ partition an interval $J\subset[0,1]$ into consecutive subintervals of length $R^{-1}$. With the [moment-curve extension operator](moment-curve-extension-operator.md) $E^{(n)}$ and a fixed [cutoff](ball-cutoff-with-band-limited-square-root.md) $\eta$ rescaled to $B'$, one has

$$
\int_{B'} |E^{(n)}_Jg(x)|^2\,dx \le C\sum_{\Delta\in\mathcal D}\int_{\mathbb R^n} |E^{(n)}_\Delta g(x)|^2\eta_{B'}(x)\,dx.
$$

The constant $C$ depends only on the dimension and the fixed cutoff, not on $R$, the center of $B'$, the subdivision, or $g$.

## Depends on

- [Extension operator for the moment curve](moment-curve-extension-operator.md)
- [A ball cutoff with band-limited square root](ball-cutoff-with-band-limited-square-root.md)

## Proof depends on

- [Localized orthogonality of nonconsecutive moment-curve pieces](moment-curve-nonconsecutive-piece-orthogonality.md)

## Sources

- J. Bourgain, C. Demeter, and L. Guth, *Proof of the main conjecture in Vinogradov's Mean Value Theorem for degrees higher than three*, Ann. of Math. 184(2) (2016), 633–682, Section 8, proof of Lemma 8.1, equation (22), [arXiv v3, p. 15](https://arxiv.org/pdf/1512.01565v3#page=15), [DOI: 10.4007/annals.2016.184.2.7](https://doi.org/10.4007/annals.2016.184.2.7).

# Localized orthogonality of nonconsecutive moment-curve pieces

**Lemma (Bourgain–Demeter–Guth, proof of Lemma 8.1).** Let $n\ge2$ be an integer, $R>0$, and $B\subset\mathbb R^n$ a ball of radius $R$. Let $g\in L^1([0,1])$ be complex valued, and partition an interval $J\subset[0,1]$ into consecutive subintervals of length $R^{-1}$. If $\mathcal A$ is a subcollection in which no two intervals are consecutive in the subdivision, then the functions $\sqrt{\eta_B}\,E^{(n)}_\Delta g$, for $\Delta\in\mathcal A$, are pairwise orthogonal in $L^2(\mathbb R^n)$. Here $E^{(n)}$ is the [moment-curve extension operator](moment-curve-extension-operator.md) and $\eta_B$ is the [rescaled cutoff](ball-cutoff-with-band-limited-square-root.md).

Multiplication by $\sqrt{\eta_B}$ confines each Fourier transform to a $1/(4R)$-neighborhood of its moment-curve arc. For nonconsecutive pieces, the arcs are separated by at least $R^{-1}$ in the first coordinate, so the neighborhoods are disjoint and Plancherel gives orthogonality.

## Depends on

- [Extension operator for the moment curve](moment-curve-extension-operator.md)
- [A ball cutoff with band-limited square root](ball-cutoff-with-band-limited-square-root.md)

## Sources

- J. Bourgain, C. Demeter, and L. Guth, *Proof of the main conjecture in Vinogradov's Mean Value Theorem for degrees higher than three*, Ann. of Math. 184(2) (2016), 633–682, Section 8, proof of Lemma 8.1, Fourier-support argument following (22), [arXiv v3, p. 15](https://arxiv.org/pdf/1512.01565v3#page=15), [DOI: 10.4007/annals.2016.184.2.7](https://doi.org/10.4007/annals.2016.184.2.7).

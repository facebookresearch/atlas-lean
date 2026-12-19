# Transfer of local moment-curve estimates to the ball weight

**Lemma (Bourgain–Demeter–Guth, Lemma 7.1 as used in Lemma 8.1).** Let $n\ge2$ be an integer, $R>0$, and $g\in L^1([0,1])$ complex valued. Let $\mathcal D$ partition an interval $J\subset[0,1]$ into consecutive subintervals of length $R^{-1}$. Use the [moment-curve extension operator and ball weight](moment-curve-extension-operator.md), denoted by $E^{(n)}$ and $w_{B_R}$, and fix a [cutoff](ball-cutoff-with-band-limited-square-root.md) $\eta$. Suppose that for every ball $B'$ of radius $R$,

$$
\int_{B'} |E^{(n)}_Jg(x)|^2\,dx \le C\sum_{\Delta\in\mathcal D}\int_{\mathbb R^n} |E^{(n)}_\Delta g(x)|^2\eta_{B'}(x)\,dx
$$

with the same constant $C$. Then for every ball $B_R$ of radius $R$,

$$
\int_{\mathbb R^n} |E^{(n)}_Jg(x)|^2w_{B_R}(x)\,dx \le C'\sum_{\Delta\in\mathcal D}\int_{\mathbb R^n} |E^{(n)}_\Delta g(x)|^2w_{B_R}(x)\,dx,
$$

where $C'$ depends only on $C$, $n$, and the fixed cutoff. In the covering argument of Lemma 7.1, each local inequality is multiplied by the value of $w_{B_R}$ at the center of its ball. The resulting sum of ball indicators dominates $w_{B_R}$ up to a constant, and the corresponding sum of rescaled cutoffs is bounded by a constant times $w_{B_R}$.

## Depends on

- [Extension operator for the moment curve](moment-curve-extension-operator.md)
- [A ball cutoff with band-limited square root](ball-cutoff-with-band-limited-square-root.md)

## Sources

- J. Bourgain, C. Demeter, and L. Guth, *Proof of the main conjecture in Vinogradov's Mean Value Theorem for degrees higher than three*, Ann. of Math. 184(2) (2016), 633–682, Section 7, proof of Lemma 7.1 ([arXiv v3, p. 13](https://arxiv.org/pdf/1512.01565v3#page=13)), and Section 8, proof of Lemma 8.1, passage from (22) to (21) ([arXiv v3, p. 15](https://arxiv.org/pdf/1512.01565v3#page=15)), [DOI: 10.4007/annals.2016.184.2.7](https://doi.org/10.4007/annals.2016.184.2.7).

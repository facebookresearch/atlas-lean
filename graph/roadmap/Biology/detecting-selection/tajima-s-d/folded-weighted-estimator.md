# Weighted estimators from the folded spectrum

For a sample of $n\ge 2$ sequences without an outgroup, let $\eta_i$ count the sites
with minor allele count $i$, for $1\le i\le m=\lfloor n/2\rfloor$. Write $d_i=2$ if
$2i=n$ and $d_i=1$ otherwise. The estimate of the scaled locus mutation rate $\theta$
from class $i$ alone is

$$
\hat\theta_i^*=\frac{\eta_i}{\phi_i},\qquad
\phi_i=\frac{n}{d_i\,i(n-i)}.
$$

For real weights $w_i^*$ with $W=\sum_{i=1}^m w_i^*\ne 0$, the folded estimator is

$$
\hat\theta^*_{w^*}=\sum_{i=1}^m \frac{w_i^*}{W}\,\hat\theta_i^*.
$$

## Depends on

- [Folded site frequency spectrum](../../coalescent-theory/site-frequency-spectrum/expected-site-frequency-spectrum/folded-count.md)

## Sources

- G. Achaz, *Frequency spectrum neutrality tests: one for all and all for one*, Genetics 183 (2009), 249–258, [author manuscript of 21 July 2009](https://smile.cnrs.fr/people/achaz/achaz_hdr.pdf#page=119), p. 7, definition of $\phi_i$ after (12) and Eqs. (13)–(14).

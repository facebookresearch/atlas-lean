# Variance of Fay and Wu's numerator and its estimate from segregating sites

Take a sample of $n\ge 2$ sequences with an outgroup. Let $\xi_i$ count sites with
$i$ derived copies. Assume the standard neutral spectrum moments at scaled locus
mutation rate $\theta$, with $i,j$ ranging from $1$ to $n-1$:

$$
E[\xi_i]=\frac{\theta}{i},\qquad
\operatorname{Cov}(\xi_i,\xi_j)=\mathbf 1_{i=j}\frac{\theta}{i}+\sigma_{ij}\theta^2,
$$

where $\mathbf 1_{i=j}$ indicates equality and $\sigma$ is Fu's covariance matrix.
Write $H=\hat\theta_\pi-\hat\theta_H$ for the **unstandardized** statistic
(Achaz's $h$). For

$$
c_i=\frac{i(n-2i)}{\binom n2},\qquad
A=\sum_i\frac{c_i^2}{i},\qquad B=\sum_{i,j} c_i c_j\sigma_{ij},
$$

its variance is $V_H=A\theta+B\theta^2$. Put $S=\sum_i\xi_i$ and
$a_k=\sum_i i^{-k}$ for $k=1,2$. Then

$$
\widehat V_H=A\frac{S}{a_1}+B\frac{S(S-1)}{a_1^2+a_2}
\qquad\text{satisfies}\qquad E[\widehat V_H]=V_H.
$$

The two substitutions estimate $\theta$ and $\theta^2$ without bias, respectively.
The estimated normalization gives $H/\sqrt{\widehat V_H}$ only when $\widehat V_H>0$;
the known-parameter normalization uses $H/\sqrt{V_H}$ only when $V_H>0$.

## Depends on

- [Fay and Wu's H statistic](../../coalescent-theory/site-frequency-spectrum/site-frequency-spectrum-under-variable-populatio/fay-wu-h.md)
- [Fu's covariance matrix](../../coalescent-theory/site-frequency-spectrum/fu-s-covariances-of-the-site-frequency-spectrum/fu-sigma.md)
- [Tajima's constant $a_1$](../../coalescent-theory/site-frequency-spectrum/segregating-sites-and-pairwise-differences/tajima-a1.md)
- [Tajima's constant $a_2$](../../coalescent-theory/site-frequency-spectrum/segregating-sites-and-pairwise-differences/tajima-a2.md)

## Proof depends on

- [Tajima's pairwise estimator](../../coalescent-theory/site-frequency-spectrum/site-frequency-spectrum-under-variable-populatio/theta-pi.md)
- [Fay and Wu's estimator](../../coalescent-theory/site-frequency-spectrum/site-frequency-spectrum-under-variable-populatio/theta-h.md)
- [Variance of a linear combination as a double sum of covariances](../../coalescent-theory/site-frequency-spectrum/covariances-of-the-site-frequency-spectrum/variance-sum-eq-sum-covariance.md)
- [Sum of the entries of Fu's matrix](../../coalescent-theory/site-frequency-spectrum/fu-s-covariances-of-the-site-frequency-spectrum/sum-sum-fu-sigma.md)

## Expansion

Separate the covariance calculation for $H$ from the unbiased estimation of the
two mutation-rate terms using the first two factorial moments of $S$.

## Sources

- G. Achaz, *Frequency spectrum neutrality tests: one for all and all for one*, Genetics 183 (2009), 249–258, [author manuscript of 21 July 2009](https://smile.cnrs.fr/people/achaz/achaz_hdr.pdf#page=116), pp. 3–6, Eq. (1) and the following two paragraphs, Eqs. (2)–(4), (7)–(9), and p. 15, Discussion, for the spectrum, numerator and normalization conventions. The explicit variance and unbiased estimator above are derived here.

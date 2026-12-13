# Boundary maximum principle for subharmonic functions

Let $\Omega$ be a nonempty bounded open subset of $\mathbb C$, and let $u:\mathbb C\to[-\infty,+\infty]$ satisfy $u(z)<+\infty$ for every $z\in\Omega$ and be upper semicontinuous and subharmonic on $\Omega$. Use the submean convention: for every $c\in\mathbb C$ and $r>0$ with $\overline{D(c,r)}\subseteq\Omega$,

$$u(c)\le\inf_{n\in\mathbb N}\frac{1}{2\pi}\int_0^{2\pi}\max\{u(c+re^{i\theta}),-n\}\,d\theta.$$

The infimum defines the normalized extended circular mean, allowing the value $-\infty$. If for each $\xi\in\partial\Omega$ we have $\limsup_{\Omega\ni z\to\xi}u(z)\le 0$, then $u(z)\le 0$ for every $z\in\Omega$.

## Sources

- J.-P. Demailly, [*Complex Analytic and Differential Geometry*](https://www-fourier.univ-grenoble-alpes.fr/~demailly/manuscripts/agbook.pdf), author version of 21 June 2012, Chapter I, §4.C.1, Theorems (4.12) and (4.14), pp. 33–34. The bounded-domain case of the maximum principle has no boundary contribution at infinity.

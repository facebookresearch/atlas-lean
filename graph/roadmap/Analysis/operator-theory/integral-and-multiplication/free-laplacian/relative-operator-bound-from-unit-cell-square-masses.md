# Relative operator bound from unit-cell square masses

On $L^2(\mathbb R,dx)$ let $H_0=-d^2/dx^2$ with domain $H^2(\mathbb R)$. Suppose a real-valued measurable potential $q\in L^2_{\rm loc}(\mathbb R)$ has uniformly bounded square integrals over the unit cells:

$$M=\sup_{j\in\mathbb Z}\int_j^{j+1}|q(x)|^2\,dx<\infty.$$

Then multiplication by $q$ has relative **operator** bound zero with respect to $H_0$. In other words, $qu\in L^2(\mathbb R)$ for every $u\in H^2(\mathbb R)$, and for every $a>0$ there is a finite $b_a\ge0$, independent of $u$, such that

$$\|qu\|_2\le a\|H_0u\|_2+b_a\|u\|_2.$$

No summability or decay of the cell masses as $|j|\to\infty$ is required. The quantity estimated is the norm of $qu$, not the quadratic form $\int q|u|^2$.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the potential has a finite square integral on each compact interval; the product is taken on its maximal square-integrable domain.
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): $H^2$ means that the function and its first two weak derivatives are square integrable, componentwise for complex functions.

## Proof depends on

- [Fourier realization of the negative Laplacian](fourier-realization-of-the-negative-laplacian.md): the free operator has domain $H^2$ and $\|u\,^{\prime}\|_2^2=\langle u,H_0u\rangle$; on smooth compactly supported functions this is also integration by parts.
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): on each unit cell $J$ choose a point where $|u|^2$ is no larger than its average. Integrating $(|u|^2)\,^{\prime}=2\operatorname{Re}(\bar u u\,^{\prime})$ from that point and using $2st\le\varepsilon t^2+s^2/\varepsilon$ gives $\sup_J|u|^2\le\varepsilon\int_J|u\,^{\prime}|^2+(1+1/\varepsilon)\int_J|u|^2$ for smooth $u$.
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): multiply each supremum estimate by the cell square mass and sum. In the resulting bound $\|qu\|_2^2\le M[\varepsilon\|u\,^{\prime}\|_2^2+(1+1/\varepsilon)\|u\|_2^2]$, use $\|u\,^{\prime}\|_2^2\le\|u\|_2\|H_0u\|_2\le(\|H_0u\|_2^2+\|u\|_2^2)/2$. Choose $M\varepsilon/2=a^2$ if $M>0$; $M=0$ is immediate.
- [Smooth compactly supported functions are a core for the free Laplacian](test-functions-are-a-core-for-the-free-laplacian.md): to pass from smooth compactly supported tests to $H^2$, first replace $q$ by $q_N=q\,\mathbf1_{\{|q|\le N\}}$. The same bound is uniform in $N$, and each bounded multiplication operator passes to the graph-norm limit.
- [Fatou's lemma](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md): for fixed $u\in H^2$, apply Fatou to $|q_Nu|^2$ to recover the estimate for $q$ itself, including domain inclusion.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=262), AMS Graduate Studies in Mathematics 157 (2014), §9.7, (9.117)–(9.118), Lemma 9.32, (9.119), and Lemma 9.33, first assertion (9.120), p. 250; cellwise proof and operator-domain conclusion, p. 251. For relative operator bound see §6.1, (6.1), p. 157.

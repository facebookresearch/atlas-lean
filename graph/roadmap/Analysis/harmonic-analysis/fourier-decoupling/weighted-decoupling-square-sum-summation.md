# Summing weighted decoupling square sums

**Lemma (Bourgain–Demeter–Guth, Section 6, consequence of Minkowski's inequality displayed in the paragraph following (17)).** Let $n\ge 1$ be an integer and $2\le p<\infty$. For any measurable $f:\mathbb R^n\to\mathbb C$ and nonnegative measurable weight $w$ on $\mathbb R^n$, write $\|f\|_{L^p(w)}=(\int_{\mathbb R^n}|f(x)|^p w(x)\,dx)^{1/p}\in[0,\infty]$. For any finite families $(f_k)_k$ of such functions and $(w_i)_i$ of such weights, one has

$$
\sum_i\left(\sum_k\|f_k\|_{L^p(w_i)}^2\right)^{p/2}
\le
\left(\sum_k\|f_k\|_{L^p(\sum_i w_i)}^2\right)^{p/2}.
$$

**Proof.** If the right-hand side is infinite, the inequality is automatic. Otherwise apply Minkowski's inequality in $\ell^{p/2}$ to the sum over $k$ of the sequences $(\|f_k\|_{L^p(w_i)}^2)_i$. For each $k$, the $p/2$ power of the sequence norm is $\sum_i\|f_k\|_{L^p(w_i)}^p=\|f_k\|_{L^p(\sum_i w_i)}^p$. Raising Minkowski's inequality to the power $p/2$ gives the claim.

## Sources

- J. Bourgain, C. Demeter, and L. Guth, *Proof of the main conjecture in Vinogradov's Mean Value Theorem for degrees higher than three*, Ann. of Math. 184(2) (2016), 633–682, Section 6, consequence of Minkowski's inequality displayed in the paragraph following (17) ([arXiv:1512.01565v3](https://arxiv.org/pdf/1512.01565), p. 13), [DOI: 10.4007/annals.2016.184.2.7](https://doi.org/10.4007/annals.2016.184.2.7).

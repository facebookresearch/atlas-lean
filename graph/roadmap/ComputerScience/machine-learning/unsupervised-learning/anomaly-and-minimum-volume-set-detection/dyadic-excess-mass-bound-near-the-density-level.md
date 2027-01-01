# Dyadic excess-mass bound near the density level

**Lemma (variant of Rigollet–Vert, Appendix A.1, equation (A.4), with general cutoffs derived below).** Let $p$ be a probability density with respect to a positive $\sigma$-finite measure $Q$ on $\mathcal X$, and fix $\lambda>0$. Suppose $Q(\{0<|p-\lambda|\le t\})\le c_0t^\gamma$ for $0<t\le\varepsilon_0$, where $c_0,\gamma,\varepsilon_0>0$. Let $\hat p_n$ be a density estimator jointly measurable in the sample and evaluation point, constructed from an i.i.d. sample of size $n$ from $p$, with sample law $\mathbb P_p$ and expectation $\mathbb E_p$. For $\eta,\varphi_n,\Delta,c_3,c_4,c_\varphi>0$, suppose that for $Q$-almost every $x\in D_p(\eta)=\{x\in\mathcal X:|p(x)-\lambda|<\eta\}$,

$$
\mathbb P_p(|\hat p_n(x)-p(x)|\ge\delta)\le c_3\exp[-c_4(\delta/\varphi_n)^2],\qquad c_\varphi\varphi_n<\delta<\Delta.
$$

Set $\tilde\Gamma_n=\{\hat p_n\ge\lambda+\ell_n\}$ for $\ell_n\ge0$. Fix $n$ and choose $a,b$ with $\varphi_n\le a$, $2\ell_n\le a$, $c_\varphi\varphi_n<a/2$, and $a<b<\min\{\eta,\varepsilon_0,\Delta\}$. Then the expected excess-mass contribution from false negatives in the band $a<p-\lambda\le b$ is bounded by

$$
\mathbb E_p\int_{\{a<p-\lambda\le b\}\setminus\tilde\Gamma_n}(p-\lambda)\,dQ\le C a^{1+\gamma},
$$

where $C$ depends only on $c_0,c_3,c_4,\gamma$.

Split the band at $2^ja$ for integers $j\ge1$. In the $j$th shell, a false negative requires $|\hat p_n-p|>2^{j-2}a$. For a nonempty shell, $2^{j-1}a<b$, so the threshold $2^{j-2}a$ lies in the stated deviation range. The margin condition and the local deviation bound give an expected shell contribution at most $c_0c_3(2^ja)^{1+\gamma}\exp[-c_4(2^{j-2}a/\varphi_n)^2]$; for the last shell the margin bound is applied at $b$ if $b<2^ja$. Since $a\ge\varphi_n$, summing these bounds gives the stated estimate.

## Sources

- P. Rigollet and R. Vert, *Optimal rates for plug-in estimators of density level sets*, Bernoulli 15(4) (2009), Definition 2.1, p. 1158; Definition 3.1, p. 1160; Appendix A.1, equations (A.1), (A.3) and (A.4), pp. 1170–1171. <https://doi.org/10.3150/09-BEJ184>

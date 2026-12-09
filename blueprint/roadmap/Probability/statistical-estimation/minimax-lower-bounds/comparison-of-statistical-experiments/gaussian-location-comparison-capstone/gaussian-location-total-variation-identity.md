# Exact total-variation distance between shifted real Gaussians

For any standard deviation $\sigma > 0$ and shift $h \in \mathbb{R}$, the total-variation distance between $N(0, \sigma^2)$ and $N(h, \sigma^2)$ equals $d_{\mathrm{TV}}(N(0, \sigma^2), N(h, \sigma^2)) = 2\Phi\bigl(\frac{|h|}{2\sigma}\bigr) - 1$, where $\Phi$ is the standard normal cumulative distribution function.

Let $\sigma > 0$, $h \in \mathbb{R}$, and $\Phi(t) = N(0, 1)((-\infty, t])$ be the standard normal cumulative distribution function. Then

$$
d_{\mathrm{TV}}\bigl(N(0, \sigma^2),\, N(h, \sigma^2)\bigr) = \sup_{B \in \mathcal{B}(\mathbb{R})} \bigl|N(0, \sigma^2)(B) - N(h, \sigma^2)(B)\bigr| = 2\Phi\!\left(\frac{|h|}{2\sigma}\right) - 1,
$$

and equivalently in total-variation ($L^1$) norm,

$$
\bigl\|N(0, \sigma^2) - N(h, \sigma^2)\bigr\|_1 = 4\Phi\!\left(\frac{|h|}{2\sigma}\right) - 2.
$$

For $h > 0$, the supremum over Borel events is attained at the half-line $A = [h/2, \infty)$.

## Proof sketch

If $h = 0$, both sides vanish since $\Phi(0) = 1/2$. By symmetry of $N(0, \sigma^2)$ under $x \mapsto -x$, assume without loss of generality that $h > 0$. Comparing the Lebesgue densities $\varphi_{\mu, \sigma^2}(x) = (2\pi\sigma^2)^{-1/2} \exp(-(x - \mu)^2/(2\sigma^2))$ gives

$$
\frac{\varphi_{h, \sigma^2}(x)}{\varphi_{0, \sigma^2}(x)} = \exp\!\left(\frac{h}{\sigma^2}\left(x - \frac{h}{2}\right)\right) \ge 1 \iff x \ge \frac{h}{2}.
$$

Thus $A = [h/2, \infty)$ is a Hahn set for $(N(0, \sigma^2), N(h, \sigma^2))$. Expressing both half-line probabilities via $\Phi$ gives $N(h, \sigma^2)([h/2, \infty)) = 1 - \Phi\bigl(-\frac{h}{2\sigma}\bigr) = \Phi\bigl(\frac{h}{2\sigma}\bigr)$ and $N(0, \sigma^2)([h/2, \infty)) = 1 - \Phi\bigl(\frac{h}{2\sigma}\bigr)$. Subtracting yields

$$
d_{\mathrm{TV}}\bigl(N(0, \sigma^2),\, N(h, \sigma^2)\bigr) = \Phi\!\left(\frac{h}{2\sigma}\right) - \left(1 - \Phi\!\left(\frac{h}{2\sigma}\right)\right) = 2\Phi\!\left(\frac{h}{2\sigma}\right) - 1,
$$

and multiplying by $2$ gives the $L^1$-norm identity.

## Depends on

- [Total variation distance between finite measures](../../../../convergence-of-measures/total-variation-distance/total-variation-dist.md)
- [Total variation norm is twice the supremum over events](../../../../../InformationTheory/information-inequalities/total-variation-and-pinsker-s-inequality/tv-dist-eq-two-mul-total-variation-dist.md)
- [Cdf gaussian Real eq std](../../../../distributions/continuous/continuity-of-the-gaussian-cdf/cdf-gaussian-real-eq-std.md)

## Proof depends on

- [Total variation is attained at a Hahn set](../../../../../InformationTheory/information-inequalities/total-variation-and-pinsker-s-inequality/total-variation-dist-eq-of-is-hahn-decom.md)
- [Total variation norm is twice the supremum over events](../../../../../InformationTheory/information-inequalities/total-variation-and-pinsker-s-inequality/tv-dist-eq-two-mul-total-variation-dist.md)
- [Cdf gaussian Real eq std](../../../../distributions/continuous/continuity-of-the-gaussian-cdf/cdf-gaussian-real-eq-std.md)

## Sources

- E. Torgersen, *Comparison of Statistical Experiments*, Cambridge University Press, 1991, Section 7.5, [DOI:10.1017/CBO9780511666353](https://doi.org/10.1017/CBO9780511666353).
- A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer, 2009, Chapter 2, Section 2.4, [DOI:10.1007/b13794](https://doi.org/10.1007/b13794).

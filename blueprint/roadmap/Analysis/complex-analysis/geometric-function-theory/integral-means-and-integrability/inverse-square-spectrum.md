# Brennan's conjecture as the value of the integral means spectrum at minus two

Let $\mathcal S$ consist of the injective holomorphic maps $f$ of the open unit disk $\mathbb D$ with $f(0)=0$ and $f'(0)=1$, and set $I_f(t,r)=\frac1{2\pi}\int_{-\pi}^{\pi}|f'(re^{i\theta})|^t\,d\theta$ for real $t$ and $0\le r<1$. For $f\in\mathcal S$ let $\beta_f(t)$ be the infimum of the $\beta$ such that $I_f(t,r)=O\big((1-r)^{-\beta}\big)$ as $r\to1^-$, and let $B_{\mathcal S}(t)=\sup_{f\in\mathcal S}\beta_f(t)$, the universal integral means spectrum of $\mathcal S$.

The *spectrum form of Brennan's conjecture* asserts that $B_{\mathcal S}(-2)=1$.

## Depends on

- [Normalized univalent functions](../hadamard-products-of-univalent-functions/class-s.md).

## Remarks

**The sources' formulation.** Hedenmalm and Shimorin: "The well-known Brennan conjecture is equivalent to the statement that $R_{CM}=2$, which may also be expressed as $B_{\mathcal S}(-2)=1$." (Section 1). Their $\beta_\varphi(t)$ is "the infimum of all values of $\beta$" for which $M_t[\varphi'](r)=O\big((1-r)^{-\beta}\big)$ as $r\to1$, with $M_t[\varphi'](r)=\frac1{2\pi}\int_{-\pi}^{\pi}|\varphi'(re^{i\theta})|^t\,d\theta$, and $B_{\mathcal S}(t)=\sup_{\varphi\in\mathcal S}\beta_\varphi(t)$ (Section 1). Bertilsson writes that Brennan's conjecture in the form (1.14) is equivalent to $\int_{|z|=r}|f'(z)|^{-2}\,d\theta=O\big((1-r)^{-1-\varepsilon}\big)$ for all $\varepsilon>0$, $f\in\mathcal S$, "in other words $B(-2)=1$" (Section 1.1).

**Known results.** Hedenmalm and Shimorin obtain, as a sample of their estimates, $B_{\mathcal S}(-2)\le1.218$ (Section 1).

**Unrefereed claims.** The unrefereed claims of a proof of Brennan's conjecture, which include $B_{\mathcal S}(-2)=1$, are quoted on [Brennan's conjecture](brennan-area-integrability.md).

## Sources

- H. Hedenmalm and S. Shimorin, "Weighted Bergman spaces and the integral means spectrum of conformal mappings", Duke Mathematical Journal 127(2) (2005), 341–393, Section 1, <https://doi.org/10.1215/s0012-7094-04-12725-3>.
- D. Bertilsson, *On Brennan's conjecture in conformal mapping*, doctoral thesis, Royal Institute of Technology, Stockholm (1999), Section 1.1, <https://www.diva-portal.org/smash/get/diva2:8593/FULLTEXT01.pdf>.

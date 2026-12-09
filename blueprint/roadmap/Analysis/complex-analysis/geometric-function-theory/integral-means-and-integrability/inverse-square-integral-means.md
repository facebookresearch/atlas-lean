# Uniform form of Brennan's conjecture

Let $\mathcal S$ consist of the injective holomorphic maps $f$ of the open unit disk $\mathbb D$ with $f(0)=0$ and $f'(0)=1$, and set $I_f(t,r)=\frac1{2\pi}\int_{-\pi}^{\pi}|f'(re^{i\theta})|^t\,d\theta$ for real $t$ and $0\le r<1$.

The *uniform form of Brennan's conjecture* asserts that there is an absolute constant $C$ such that $I_f(-2,r)\le C/(1-r)$ for every $f\in\mathcal S$ and every $0\le r<1$.

## Depends on

- [Normalized univalent functions](../hadamard-products-of-univalent-functions/class-s.md).

## Remarks

**The source's version.** Bertilsson: "Let $f$ be a one-to-one analytic function in the unit disc with $f'(0)=1$. Brennan's conjecture states that for every $\varepsilon>0$ $\int_0^{2\pi}|f'(re^{i\theta})|^{-2}\,d\theta=O\big((1-r)^{-1-\varepsilon}\big)$ (*). We do some work on the following reformulations, which we prove are equivalent. $\int_0^{2\pi}|f'(re^{i\theta})|^{-2}\,d\theta\le\frac{C}{1-r}$, where $C$ is an absolute constant. (1)" (Abstract), and "By (1.21) Brennan's conjecture can be stated: There exists a constant $C$ such that for all $f\in\mathcal S$ $\int_{|z|=r}|f'(z)|^{-2}\,d\theta\le C\int_{|z|=r}|k'(z)|^{-2}\,d\theta$, $0\le r<1$, (1.23) where $k$ is the Koebe function" (Section 1.2, summary of Chapter 5). Bertilsson's integral omits the factor $1/(2\pi)$ of $I_f$.

**Unrefereed claims.** The unrefereed claims of a proof of Brennan's conjecture are quoted on [Brennan's conjecture](brennan-area-integrability.md).

## Sources

- D. Bertilsson, *On Brennan's conjecture in conformal mapping*, doctoral thesis, Royal Institute of Technology, Stockholm (1999), Abstract and Section 1.2, <https://www.diva-portal.org/smash/get/diva2:8593/FULLTEXT01.pdf>.

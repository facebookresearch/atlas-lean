# Bryc–Varadhan equivalence of Laplace principle and large deviation principle

On a Polish space, a family of random elements satisfies a large deviation principle with a good rate function $I$ if and only if it satisfies the Laplace principle with the same rate function $I$.

Let $(\mathcal{X}, d)$ be a Polish space, let $(X^\varepsilon)_{\varepsilon > 0}$ be $\mathcal{X}$-valued random elements, and let $I : \mathcal{X} \to [0, \infty]$ be a good rate function (meaning every sublevel set $\{x \in \mathcal{X} : I(x) \le \alpha\}$ is compact for $\alpha < \infty$). Say that $(X^\varepsilon)$ satisfies the **Laplace principle** at speed $\varepsilon^{-1}$ with rate function $I$ if for every bounded continuous function $h \in C_b(\mathcal{X}, \mathbb{R})$,

$$
\lim_{\varepsilon \downarrow 0} \bigl(-\varepsilon \log \mathbb{E}\bigl[\exp(-h(X^\varepsilon)/\varepsilon)\bigr]\bigr) = \inf_{x \in \mathcal{X}} \bigl\{ I(x) + h(x) \bigr\}.
$$

**Theorem (Equivalence of Laplace principle and LDP).** On a Polish space $\mathcal{X}$, $(X^\varepsilon)_{\varepsilon > 0}$ satisfies the large deviation principle at speed $\varepsilon^{-1}$ with good rate function $I$ if and only if it satisfies the Laplace principle at speed $\varepsilon^{-1}$ with the same good rate function $I$. Combined with the Boué–Dupuis formula, this turns the proof of an LDP into establishing the Laplace upper and lower bounds via stochastic control.

## Depends on

- [Varadhan's integral lemma](../../varadhan-s-integral-lemma/tendsto-log-lintegral-exp.md)
- [Good rate function](../../large-deviation-principle/is-good-rate-function.md)
- [Large deviation principle at speed $a_N$](../../large-deviation-principle/satisfies-ldpat-speed.md)

## Proof depends on

- [Varadhan's integral lemma](../../varadhan-s-integral-lemma/tendsto-log-lintegral-exp.md)
- [Good rate function](../../large-deviation-principle/is-good-rate-function.md)
- [Large deviation principle at speed $a_N$](../../large-deviation-principle/satisfies-ldpat-speed.md)

## Sources

- A. Budhiraja and P. Dupuis, *Analysis and Approximation of Rare Events: Representations and Weak Convergence Methods*, Probability Theory and Stochastic Modelling 94, Springer (2019), Chapter 1, Theorem 1.8, [Springer](https://doi.org/10.1007/978-1-4939-9579-0).
- A. Dembo and O. Zeitouni, *Large Deviations Techniques and Applications*, 2nd ed., Springer (2010; 2nd ed., orig. 1998), Chapter 4, Section 4.4, Theorem 4.4.2, [Springer](https://doi.org/10.1007/978-3-642-03311-7).
- M. Boué and P. Dupuis, *A variational representation for certain functionals of Brownian motion*, Ann. Probab. 26 (1998), 1641–1659, Section 4.2, Definition 4.2, [Project Euclid](https://doi.org/10.1214/aop/1022855876).
- P. Dupuis and K. Spiliopoulos, *Large deviations for multiscale diffusion via weak convergence methods*, Stochastic Process. Appl. 122 (2012), 1947–1987, Section 2, Definition 2.1 and the sentence following it, [Elsevier](https://doi.org/10.1016/j.spa.2011.12.006), [arXiv:1011.5933v1](https://arxiv.org/abs/1011.5933v1).

# Expectation propagation fixed points are stationary points of a constrained free energy

Expectation propagation's fixed points are exactly the regular stationary points of a Bethe-type free energy in which marginal consistency is replaced by matching of expected sufficient statistics.

**Theorem (EP as constrained free-energy stationarity).** Let $\nu$ be a base measure on a measurable space and $p(x)\propto\prod_{a=1}^{n}t_a(x)$, $n\ge2$, with nonnegative integrable factors $t_a$ (densities with respect to $\nu$) such that $0<\int\prod_at_a\,d\nu<\infty$. Let $\mathcal Q=\{q_\eta(x)=\exp(\langle\eta,s(x)\rangle-\Psi(\eta))\}$ be a regular exponential family with respect to $\nu$, with sufficient statistic $s$ and natural parameters $\eta$ in an open set. Expectation propagation maintains site terms $\tilde t_a(x)=\exp(\langle\lambda_a,s(x)\rangle)$, which are unnormalized, the global approximation $q\propto\prod_a\tilde t_a$, the cavities $q^{\setminus a}\propto q/\tilde t_a$ and the tilted laws $\hat p_a\propto t_a\,q^{\setminus a}$, and updates $\lambda_a$ so that $\mathbb E_q[s]=\mathbb E_{\hat p_a}[s]$. Consider the free energy, for probability densities $b_1,\dots,b_n$ with $b_a\ll t_a\,\nu$ and $q\in\mathcal Q$,

$$
F(b_1,\dots,b_n,q)=\sum_{a=1}^{n}\int b_a\log\frac{b_a}{t_a}\,d\nu+(n-1)\,H(q),\qquad H(q)=-\int q\log q\,d\nu,
$$

under the constraints $\mathbb E_{b_a}[s]=\mathbb E_q[s]$ for all $a$. Then, whenever all cavities and tilted laws are normalizable with finite moments of $s$, the beliefs $(q,\hat p_1,\dots,\hat p_n)$ induced by fixed points of expectation propagation (fixed points being taken modulo constant rescaling of the site terms) are exactly the stationary points of $F$ under these constraints at which every $b_a$ is positive $t_a\nu$-almost everywhere. Here stationary means that the derivative of $F$ vanishes along all variations $b_a(1+\epsilon h_a)$ with bounded measurable $h_a$, together with smooth variations of $\eta$, that keep the total masses and the moment constraints. (An interior in the sense of the $L^1$ norm would not do: the densities have no interior points there.) At such points $b_a=\hat p_a\propto t_a\exp(\langle\eta_{\setminus a},s\rangle)$, where the multipliers of the moment constraints, with the sign convention making this exponent positive, are the cavity natural parameters $\eta_{\setminus a}$, and the site parameters are $\lambda_a=\eta-\eta_{\setminus a}$ for the natural parameter $\eta$ of $q$; when, for every $a$, no nonzero linear function of $s$ is constant $t_a\nu$-almost everywhere, so that the natural parameter is identifiable on every tilted support, and the common moment vector is interior to the range of moments on that support, the site parameters, modulo these constant scales, are in one-to-one correspondence with the stationary points; otherwise only the induced beliefs are determined. Minimality of $\mathcal Q$ alone does not suffice: a factor supported at one point gives the same tilted law for all site parameters. Loopy belief propagation is the case of discrete variables and the family $\mathcal Q$ of all fully factorized positive laws.

## Expansion

Stationarity in $b_a$ gives $b_a\propto t_a\exp(\langle\eta_{\setminus a},s\rangle)$ with $\eta_{\setminus a}$ the multiplier of the $a$-th moment constraint, and stationarity in $q$ gives $q$ in the exponential family with natural parameter $\eta$ determined by the multipliers; matching these with $\hat p_a\propto t_aq/\tilde t_a$ identifies $\eta_{\setminus a}$ with the cavity parameter and $\eta-\eta_{\setminus a}$ with the site parameter, and the moment constraints become the EP fixed-point equations. A good expansion adds pages for cavity and tilted laws, moment matching in exponential families, the expectation-constrained free energy and the reduction to belief propagation.

## Depends on

- [Log-partition (cumulant) function of a finite exponential family](../../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/exponential-families/log-partition.md)
- [Gibbs variational principle, upper bound](../../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/exponential-families/sum-mul-inner-sub-log-le.md)
- [The ELBO is the log evidence minus the KL divergence](../../bayesian-inference-and-sampling/mean-field-variational-inference/elbo-eq-log-evidence-sub-kl.md)

## Proof depends on

- [Log-partition (cumulant) function of a finite exponential family](../../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/exponential-families/log-partition.md)
- [Gibbs variational principle, upper bound](../../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/exponential-families/sum-mul-inner-sub-log-le.md)
- [Loopy belief propagation fixed points are stationary points of the Bethe free energy](../loopy-belief-propagation-and-bethe-free-energy/bp-fixed-points-are-bethe-stationary-points.md)

## Sources

- T. Heskes, M. Opper, W. Wiegerinck, O. Winther, O. Zoeter, *Approximate inference techniques with expectation constraints*, Journal of Statistical Mechanics: Theory and Experiment, November 2005 issue, 2005. Sections 3-4 (expectation-constrained free energies and the fixed points of expectation propagation).
- M. Opper, O. Winther, *Expectation consistent approximate inference*, Journal of Machine Learning Research 6:2177-2204, 2005. Section 2 and Appendix B (expectation consistency and its Gibbs free energy). [https://jmlr.org/papers/v6/opper05a.html](https://jmlr.org/papers/v6/opper05a.html)
- T. P. Minka, *Expectation propagation for approximate Bayesian inference*, Proceedings of UAI 2001, 2001 (arXiv:1301.2294v1). Sections 3-4. <https://arxiv.org/abs/1301.2294v1>

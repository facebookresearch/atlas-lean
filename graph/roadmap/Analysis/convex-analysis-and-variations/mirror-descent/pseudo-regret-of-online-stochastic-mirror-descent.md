# Pseudo-regret of online stochastic mirror descent

Let $F : \bar D \to \mathbb R$ be a [Legendre function](legendre-function.md) on the closure of a nonempty open convex set
$D \subseteq \mathbb R^d$, with dual space $D^*$, let $K \subseteq \bar D$ be a compact convex set with $K \cap D \neq \emptyset$,
and let $\eta > 0$. Let $\ell_1, \dots, \ell_n$ be functions on $K$, fixed before play, each with a subgradient
$\nabla \ell_t(x)$ chosen at every point $x \in K$. Let $x_1, \dots, x_n$ be
[online mirror descent](online-mirror-descent-with-a-legendre-function.md) with $F$ and learning rate $\eta$, driven by
integrable random vectors $\tilde g_1, \dots, \tilde g_n$ such that, for every $t$, $\nabla F(x) - \eta \tilde g_t \in D^*$
for all $x \in K \cap D$ and $\mathbb E[\tilde g_t \mid x_t] = \nabla \ell_t(x_t)$, and let the forecaster play $x_t$ in round $t$. Then

$$
\mathbb E \sum_{t=1}^{n} \ell_t(x_t) - \min_{x \in K} \sum_{t=1}^{n} \ell_t(x)
\le \frac{\sup_{x \in K} F(x) - F(x_1)}{\eta}
+ \frac{1}{\eta} \sum_{t=1}^{n} \mathbb E\, D_{F^*}\big(\nabla F(x_t) - \eta \tilde g_t,\ \nabla F(x_t)\big),
$$

where $D_{F^*}$ is the Bregman divergence of the conjugate $F^*$, defined on $D^*$ by the
[gradient of the conjugate](gradient-of-the-conjugate-of-a-legendre-function.md).

## Depends on

- [Legendre function](legendre-function.md)
- [Gradient of the conjugate of a Legendre function](gradient-of-the-conjugate-of-a-legendre-function.md)
- [Online mirror descent with a Legendre function](online-mirror-descent-with-a-legendre-function.md)

## Proof depends on

- [Regret of online mirror descent with a Legendre function](regret-of-online-mirror-descent-with-a-legendre-function.md)
- [Online mirror descent with a Legendre function](online-mirror-descent-with-a-legendre-function.md)
- [Cond Exp Given comp prod ae eq of indep Fun](../../../Probability/foundations/conditional-expectation/cond-exp-given-comp-prod-ae-eq-of-indep.md)

## Sources

- S. Bubeck and N. Cesa-Bianchi, *Regret Analysis of Stochastic and Nonstochastic Multi-armed Bandit Problems*, Foundations and Trends in Machine Learning 5(1) (2012), 1–122, doi:10.1561/2200000024; the version read is arXiv:1204.5721v2, whose page numbers are those of the journal version, Section 5.3, Theorem 5.5, pp. 75–76, and its proof, p. 76, in the case where the played point $\tilde x_t$ is $x_t$ itself, the case in which the proof of Theorem 6.1 (p. 94) applies it; the proof applies Theorem 5.3 to the linear losses $x \mapsto \tilde g_t^{\top} x$ and uses $\mathbb E[\tilde g_t \mid x_t] = \nabla \ell_t(x_t)$. The source plays a random perturbation $\tilde x_t$ of $x_t$ and adds to the bound the term $\sum_t \mathbb E\big[\|x_t - \tilde x_t\|\, \|\tilde g_t\|_*\big]$. That bound is false as stated: with $d = 1$, $K = [-1, 1]$, $F(x) = x^2/2$, $\ell_t(x) = x^2$, $\tilde g_t = 0$ and $\tilde x_t = \pm 1$ with probability $1/2$ each, the pseudo-regret is $n$ while the bound is $1/(2\eta)$. Its proof bounds $\ell_t(\tilde x_t) - \ell_t(x_t)$ by $\|x_t - \tilde x_t\|\, \|\tilde g_t\|_*$, where convexity gives a subgradient at $\tilde x_t$ instead of the estimate. The statement keeps the case without perturbation, where that term vanishes and the source's proof applies as written. The source's companion bound for linear losses, said to follow from the same computations, is left out. The source bounds the pseudo-regret with the minimum outside an expectation; for losses fixed before play it is the left side above.

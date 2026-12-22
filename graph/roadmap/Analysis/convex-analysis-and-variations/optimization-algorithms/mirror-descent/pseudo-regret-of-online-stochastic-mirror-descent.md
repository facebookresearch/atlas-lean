# Pseudo-regret of online stochastic mirror descent

Take a [Legendre function](legendre-function.md) $F : \bar D \to \mathbb R$ on the closure of a nonempty open convex
set $D \subseteq \mathbb R^d$, with dual space $D^*$, a compact convex set $K \subseteq \bar D$ with $K \cap D \neq \emptyset$,
and a real $\eta > 0$. Let $\ell_1, \dots, \ell_n$ be functions on $K$, fixed before play, each with a subgradient
$\nabla \ell_t(x)$ chosen at every point $x \in K$. Let $x_1, \dots, x_n$ be
[online mirror descent](online-mirror-descent-with-a-legendre-function.md) with $F$ and learning rate $\eta$, driven by
integrable random vectors $\tilde g_1, \dots, \tilde g_n$ such that, for every $t$, $\nabla F(x) - \eta \tilde g_t \in D^*$
for all $x \in K \cap D$ and $\mathbb E[\tilde g_t \mid x_t] = \nabla \ell_t(x_t)$, and let the forecaster play $x_t$ in round $t$. Then

$$
\mathbb E \sum_{t=1}^{n} \ell_t(x_t) - \min_{x \in K} \sum_{t=1}^{n} \ell_t(x)
\le \frac{\sup_{x \in K} F(x) - F(x_1)}{\eta}
+ \frac{1}{\eta} \sum_{t=1}^{n} \mathbb E\, D_{F^*}\big(\nabla F(x_t) - \eta \tilde g_t,\ \nabla F(x_t)\big),
$$

where $D_{F^*}$ is the Bregman divergence built from the conjugate $F^*$ on $D^*$ (see the
[gradient of the conjugate](gradient-of-the-conjugate-of-a-legendre-function.md)).

## Depends on

- [Legendre function](legendre-function.md)
- [Gradient of the conjugate of a Legendre function](gradient-of-the-conjugate-of-a-legendre-function.md)
- [Online mirror descent with a Legendre function](online-mirror-descent-with-a-legendre-function.md)

## Proof depends on

- [Regret of online mirror descent with a Legendre function](regret-of-online-mirror-descent-with-a-legendre-function.md)
- [Online mirror descent with a Legendre function](online-mirror-descent-with-a-legendre-function.md)
- [Taking out what is known](../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/cond-exp-mul-of-strongly-measurable-left.md)
- [The conditional expectation has the integrals of the function over the conditioning σ-field](../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/set-integral-cond-exp.md)

## Sources

- S. Bubeck and N. Cesa-Bianchi, *Regret Analysis of Stochastic and Nonstochastic Multi-armed Bandit Problems*, Foundations and Trends in Machine Learning 5(1) (2012), 1–122, doi:10.1561/2200000024; the version read is arXiv:1204.5721v2, whose page numbers are those of the journal version, Section 5.3, Theorem 5.5, pp. 75–76, and its proof, p. 76, in the case where the played point $\tilde x_t$ is $x_t$ itself, the case that the proof of Theorem 6.1 (p. 94) uses. Theorem 5.5 takes $F$ on $\bar D \supset K$; the condition $K \cap D \neq \emptyset$ comes from the source's description of the method (p. 71). The source plays a random perturbation $\tilde x_t$ of $x_t$ and adds to the bound the term $\sum_t \mathbb E\big[\|x_t - \tilde x_t\|\, \|\tilde g_t\|_*\big]$; that bound is false as stated, and the statement keeps the case without perturbation. The source's companion bound for linear losses is left out. The source bounds the pseudo-regret, with the minimum outside an expectation; the statement takes losses fixed before play.

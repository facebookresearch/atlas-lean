# Existence and uniqueness of the output–beliefs fixed point

Let $\Omega$ be a compact subset of a Euclidean space, the island types. For each $\omega \in \Omega$, let $\mathcal{P}(\cdot \mid \omega)$ be a probability measure on $\Omega$, the island's belief about its trading partner's type, such that $\omega \mapsto \int g\,d\mathcal{P}(\cdot \mid \omega)$ is
continuous for every continuous $g$. Let $A : \Omega \to (0, \infty)$ be continuous, and let $K > 0$, $\theta \in (0, 1)$, $\epsilon > 1$, $\vartheta = \theta/\epsilon$ and $\eta \in (0, 1)$. For a continuous output function $y : \Omega \to (0, \infty)$, the source's (6)–(7) read

$$y(\omega) = \bigl(\theta^\vartheta A(\omega)K^{1-\theta}\bigr)^{1/(1-\vartheta)}\Bigl(\int_\Omega p(\omega, \omega')\,\mathcal{P}(d\omega' \mid \omega)\Bigr)^{\vartheta/(1-\vartheta)},\qquad p(\omega, \omega') = y(\omega)^{-\eta}y(\omega')^\eta .$$

Put

$$f(\omega) = \frac{1}{1-\vartheta}\log\bigl(\theta^\vartheta A(\omega)K^{1-\theta}\bigr),\qquad \alpha = \frac{\eta}{\eta + (1-\vartheta)/\vartheta} \in (0, 1) .$$

1. *Best-response form* (equation (8)). A continuous $y > 0$ satisfies (6)–(7) at every $\omega$ if and only if $x = \log y$ satisfies

    $$x(\omega) = (1 - \alpha)f(\omega) + \frac{\alpha}{\eta}\log\int_\Omega e^{\eta x(\omega')}\,\mathcal{P}(d\omega' \mid \omega)\qquad\text{for all }\omega \in \Omega .$$

2. *Existence and uniqueness* (Theorem 1). The right side defines a map $T$ from the continuous functions on $\Omega$ to themselves that is a contraction with modulus $\alpha$ in the supremum norm. Hence there is exactly one
    continuous $y > 0$ satisfying (6)–(7), and $\log y$ is the limit of the iterates $T^nx_0$ from any continuous $x_0$.

*Proof.*

*Part 1.*

- *Taking logs.* Substituting (7), $\int p\,d\mathcal{P} = y(\omega)^{-\eta}\int e^{\eta x}\,d\mathcal{P}$. So the logarithm of (6) is

    $$x(\omega) = f(\omega) + \frac{\vartheta}{1-\vartheta}\Bigl(-\eta x(\omega) + \log\int e^{\eta x}\,d\mathcal{P}(\cdot \mid \omega)\Bigr) .$$

- *Solving for $x(\omega)$.* Collecting terms,

    $$x(\omega)(1 - \vartheta + \vartheta\eta) = (1 - \vartheta)f(\omega) + \vartheta\log\int e^{\eta x}\,d\mathcal{P} .$$

    Dividing by $1 - \vartheta + \vartheta\eta > 0$ and using $(1-\vartheta)/(1 - \vartheta + \vartheta\eta) = 1 - \alpha$ and $\vartheta/(1 - \vartheta + \vartheta\eta) = \alpha/\eta$ gives the
    displayed equation. Each step is reversible.

*Part 2.*

- *$T$ preserves continuity.* For continuous $x$, $e^{\eta x}$ is continuous and positive, so $\omega \mapsto \int e^{\eta x}\,d\mathcal{P}(\cdot \mid \omega)$ is continuous and positive by assumption, and $Tx$ is continuous.
- *Contraction.* If $\|x - x'\|_\infty \le d$, then $e^{\eta x} \le e^{\eta d}e^{\eta x'}$ pointwise, so

    $$\frac1\eta\log\int e^{\eta x}\,d\mathcal{P} \le \frac1\eta\log\int e^{\eta x'}\,d\mathcal{P} + d .$$

    By symmetry $\|Tx - Tx'\|_\infty \le \alpha d$.

- *Fixed point.* Since the space of continuous functions on compact $\Omega$ is complete under the supremum norm, the Banach fixed-point theorem gives a unique fixed point and convergence of the iterates. By part 1, $y = e^x$ is the unique continuous
  solution of (6)–(7). $\square$

In the source, the economy is a continuum of islands, each with Cobb–Douglas preferences over its own good and its partner's good (the share of expenditure on the partner's good is $\eta$), a firm using labor and a fixed
land endowment $K$, and $\vartheta = \theta/\epsilon$, where $\epsilon > 1$ parametrizes the Frisch elasticity of labor supply. The types $\omega \in \Omega_t$ collect an island's productivity and signals, including signals correlated with a sentiment shock, and
$p_t(\omega, \omega')$ is the terms of trade. Proposition 1, which derives (6)–(7) from household and firm optimality and market clearing, is taken as given here. The results on how sentiments drive aggregate
fluctuations (Theorem 2, Propositions 2–7) are not stated here.

## Depends on

None.

## Proof depends on

- [Banach's fixed-point theorem: existence](../../../../Analysis/fixed-point-theory/banach-contraction-principle/fixed-point-is-fixed-pt.md)
- [Banach's fixed-point theorem: uniqueness](../../../../Analysis/fixed-point-theory/banach-contraction-principle/fixed-point-unique.md)
- [Iterates of a contracting map converge to its fixed point](../../../../Analysis/fixed-point-theory/banach-contraction-principle/tendsto-iterate-fixed-point.md)

## Sources

- G.-M. Angeletos and J. La'O, "Sentiments", *Econometrica* 81(2):739–779, 2013, <https://doi.org/10.3982/ecta10008>, Section 3, Proposition 1, equations (6)–(8), and Theorem 1 (pp.746–749).

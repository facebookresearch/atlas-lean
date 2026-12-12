# Hammond–Leffler Transition-State Position Inequality

If a reaction's free-energy profile is perturbed by a driving force that grows linearly with reaction progress, the Leffler sensitivity $\alpha=d\Delta G^{\ddagger}/d\Delta G^{\circ}$ equals the fractional position of the transition state, lies strictly between 0 and 1, and the transition state moves earlier as the reaction becomes more exergonic.

Let the reaction progress be $x\in[0,1]$, with the reactant state at $x=0$ and the product state at $x=1$. Let $G_0\in C^2([0,1])$ be a reference free-energy profile, and for a driving-force parameter $\delta\in\mathbb{R}$ consider the linearly perturbed family

$$
G(x;\delta)=G_0(x)+\delta\,x .
$$

The standard reaction free energy is $\Delta G^{\circ}(\delta)=G(1;\delta)-G(0;\delta)=\Delta G^{\circ}(0)+\delta$. Let $J$ be an open interval of $\delta$ values and $x^{\ddagger}:J\to(0,1)$ a continuous map such that $x^{\ddagger}(\delta)$ is the transition state of $G(\cdot;\delta)$, namely a point at which $\partial_xG(x^{\ddagger}(\delta);\delta)=0$ and $\partial_x^2G(x^{\ddagger}(\delta);\delta)=G_0''(x^{\ddagger}(\delta)) < 0$. The free energy of activation is $\Delta G^{\ddagger}(\delta)=G(x^{\ddagger}(\delta);\delta)-G(0;\delta)$.

Theorem. On $J$ the map $x^{\ddagger}$ is $C^1$ and

$$
\alpha(\delta):=\frac{d\Delta G^{\ddagger}/d\delta}{d\Delta G^{\circ}/d\delta}=x^{\ddagger}(\delta)\in(0,1),\qquad \frac{dx^{\ddagger}}{d\delta}=-\frac{1}{G_0''(x^{\ddagger}(\delta))}>0 .
$$

Consequently the transition state is reactant-like ($\alpha$ near 0) or product-like ($\alpha$ near 1) according to its position, and decreasing $\Delta G^{\circ}$ (a more exergonic reaction) strictly moves the transition state toward the reactant and strictly decreases $\alpha$, while increasing $\Delta G^{\circ}$ moves it toward the product.

## Context

This is the precise content of the Hammond postulate and Leffler's rate–equilibrium relation in the linear-perturbation model: the sensitivity of the barrier to the driving force measures how far along the reaction coordinate the transition state lies. It is the standard interpretive tool for Brønsted and phi-value analyses.

## Depends on

None.

## Proof depends on

None.

## Expansion

The implicit function theorem applied to $F(x,\delta)=G_0'(x)+\delta=0$ at a point where $\partial_xF=G_0''(x^{\ddagger}) < 0$ shows that the continuous branch $x^{\ddagger}$ is $C^1$ with $dx^{\ddagger}/d\delta=-1/G_0''(x^{\ddagger})$. Differentiating $\Delta G^{\ddagger}(\delta)=G_0(x^{\ddagger}(\delta))+\delta\,x^{\ddagger}(\delta)-G_0(0)$ and using $G_0'(x^{\ddagger})+\delta=0$ (the envelope theorem) gives $d\Delta G^{\ddagger}/d\delta=x^{\ddagger}$, while $d\Delta G^{\circ}/d\delta=1$. The inequalities follow from $x^{\ddagger}\in(0,1)$ and $G_0'' < 0$ at the transition state. Prerequisites are the one-variable implicit function theorem, the envelope theorem for a parametrized critical point, and the chain rule.

## Sources

- J. E. Leffler, Parameters for the description of transition states, Science 117 (1953) 340–341. [doi:10.1126/science.117.3039.340](https://doi.org/10.1126/science.117.3039.340)
- G. S. Hammond, A correlation of reaction rates, J. Am. Chem. Soc. 77 (1955) 334–338. [doi:10.1021/ja01607a027](https://doi.org/10.1021/ja01607a027)

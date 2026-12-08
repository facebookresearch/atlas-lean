# Stability of the trivial state in hematopoiesis

This page concerns the trivial steady state of the stem cell–growth factor delay model of hematopoiesis, in which the stem cells are extinct and the growth factor is saturated. It asks when this state is locally asymptotically stable, for all values of the cell-cycle duration.

Let $Q(t)$ be the quiescent hematopoietic stem cell population, $M(t)$ the circulating mature blood cell population and $E(t)$ the growth factor concentration. Proliferating stem cells divide after a cell-cycle duration $\tau>0$ and die by apoptosis at rate $\gamma\ge 0$ during the cycle. The model is the delay system

$$
\begin{aligned}
Q'(t) &= -\delta Q(t) - g(Q(t)) - \beta(Q(t),E(t))\,Q(t) + 2e^{-\gamma\tau}\beta(Q(t-\tau),E(t-\tau))\,Q(t-\tau),\\
M'(t) &= -\mu M(t) + g(Q(t)),\\
E'(t) &= -kE(t) + f(M(t)),
\end{aligned}
$$

with the hypotheses:

- $\delta\ge 0$ (death of quiescent cells), $\mu>0$ (clearance of mature cells), $k>0$ (degradation of growth factor);
- the differentiation flux $g$ is $C^1$, nonnegative, $g(0)=0$, and $Q\mapsto g(Q)/Q$ is nondecreasing, so that $0\le g'(0)\le g(Q)/Q\le g'(Q)$ for $Q>0$;
- the feedback $f$ is $C^1$, positive and decreasing, with $f(M)\to 0$ as $M\to\infty$;
- the reintroduction rate $\beta(Q,E)$ is $C^1$, increasing in $E$ with $\beta(Q,0)=0$, and decreasing in $Q$.

Write $\beta_0:=\beta(0,f(0)/k)$. Condition 1 is $\delta+g'(0)>(2e^{-\gamma\tau}-1)\beta_0$, and condition 2 is $\delta+g'(0)<(2e^{-\gamma\tau}-1)\beta_0$. The trivial steady state is the constant solution $(0,0,f(0)/k)$ (extinction of the stem cells with saturated growth factor). Under condition 1 it is the only steady state, and under condition 2 there is also a unique positive one, see [Steady states of the hematopoiesis delay model](steady-states-of-the-hematopoiesis-delay-model.md).

**Proposition.** Under condition 1 the trivial steady state is locally asymptotically stable for every $\tau\ge0$; under condition 2 it is unstable for every $\tau\ge0$. The system thus undergoes a transcritical bifurcation at $\delta+g'(0)=(2e^{-\gamma\tau}-1)\beta_0$.

## Expansion

Linearising at the trivial state gives a scalar characteristic equation $\lambda+A-Be^{-\lambda\tau}=0$ with $A=\delta+g'(0)+\beta_0>0$ and $B=2e^{-\gamma\tau}\beta_0$; the classical Hayes criterion for this equation gives stability for all $\tau$ when $A>B$ and a nonnegative real root for all $\tau$ when $A<B$.

## Sources

- M. Adimy, F. Crauste, S. Ruan, "Modelling hematopoiesis mediated by growth factors with applications to periodic hematological diseases", Section 3, Proposition 3.1. <https://doi.org/10.48550/arXiv.0904.2501>

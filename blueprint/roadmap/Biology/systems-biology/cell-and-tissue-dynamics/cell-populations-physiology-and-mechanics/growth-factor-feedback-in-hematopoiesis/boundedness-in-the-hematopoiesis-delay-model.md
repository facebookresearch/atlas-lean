# Boundedness in the hematopoiesis delay model

This page concerns the stem cell–growth factor delay model of hematopoiesis, three delay differential equations for quiescent stem cells, mature blood cells and a growth factor. It asks under which conditions on the reintroduction rate and the losses of quiescent cells all solutions stay bounded in time.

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

The initial history of a solution is its values $(Q,M,E)$ on the interval $[-\tau,0]$. It is nonnegative when all these values are nonnegative.

**Proposition.** Consider solutions with nonnegative initial history. If moreover $\lim_{Q\to\infty}\beta(Q,E)=0$ for every $E\ge0$ and $\delta+g'(0)>0$, then all solutions are bounded.

## Sources

- M. Adimy, F. Crauste, S. Ruan, "Modelling hematopoiesis mediated by growth factors with applications to periodic hematological diseases", Section 2, Proposition 2.1. <https://doi.org/10.48550/arXiv.0904.2501>

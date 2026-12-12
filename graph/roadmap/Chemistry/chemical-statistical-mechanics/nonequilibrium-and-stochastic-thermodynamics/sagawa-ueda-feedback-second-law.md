# Sagawa-Ueda Generalized Second Law with Feedback

Under measurement and feedback control, a system coupled to a heat bath obeys a generalized Jarzynski equality in which the stochastic mutual information enters the exponent, so the extractable work can exceed the free-energy decrease by at most $k_{B}T$ times the mutual information.

Let $X$ and $\mathcal{Y}$ be finite sets, $\beta=1/(k_{B}T)>0$, and $H(x,\lambda)$ an energy function, $C^{1}$ in the control parameter $\lambda$. For each $\lambda$ let rates $w_{\lambda}(x'\to x)$ define an irreducible chain satisfying detailed balance with respect to $e^{-\beta H(\cdot,\lambda)}$, and set $F(\lambda)=-\beta^{-1}\ln\sum_{x}e^{-\beta H(x,\lambda)}$. Fix $0\le t_{m}\le\tau$. For each outcome $y\in\mathcal{Y}$ let $\lambda_{y}:[0,\tau]\to\mathbb{R}$ be piecewise $C^{1}$ with $\lambda_{y}(t)=\lambda_{0}(t)$ for $t\le t_{m}$ independent of $y$ (causality). The process: $x(0)\sim e^{-\beta(H(\cdot,\lambda_{0}(0))-F(\lambda_{0}(0)))}$; at time $t_{m}$ an outcome $y$ is drawn with probability $P(y\mid x(t_{m}))$, without disturbing $x$; the protocol $\lambda_{y}$ is then followed. Let $P(y)=\mathbb{E}[P(y\mid x(t_{m}))]$, assume $P(y\mid x)>0$ for every $x\in X$ and $y\in\mathcal{Y}$ (so in particular $P(y)>0$), and define

$$
W=\int_{0}^{\tau}\dot\lambda_{y}(t)\,\partial_{\lambda}H\big(x(t),\lambda_{y}(t)\big)\,dt,\qquad
\Delta F_{y}=F(\lambda_{y}(\tau))-F(\lambda_{y}(0)),\qquad
I=\ln\frac{P(y\mid x(t_{m}))}{P(y)} .
$$

Then

$$
\mathbb{E}\Big[e^{-\beta(W-\Delta F_{y})-I}\Big]=1 ,
$$

and consequently the mean extracted work $W_{\mathrm{ext}}=-\mathbb{E}[W]$ satisfies

$$
W_{\mathrm{ext}}\le-\mathbb{E}[\Delta F_{y}]+k_{B}T\,\mathbb{E}[I],
$$

where $\mathbb{E}[I]\ge0$ is the mutual information between $x(t_{m})$ and $y$.

## Context

This result resolves the thermodynamics of Maxwell's demon at the level of fluctuations and sets the fundamental limit on work extraction by feedback in information-driven molecular engines and single-molecule experiments.

## Depends on

None.

## Proof depends on

None.

## Expansion

Writing the joint law of a trajectory and outcome as $P_{\lambda_{y}}[x(\cdot)]\,P(y\mid x(t_{m}))$, the factor $e^{-I}$ replaces $P(y\mid x(t_{m}))$ by $P(y)$, so the left side equals $\sum_{y}P(y)\,\mathbb{E}_{\lambda_{y}}[e^{-\beta(W-\Delta F_{y})}]$, where $\mathbb{E}_{\lambda_{y}}$ is the expectation for the fixed protocol $\lambda_{y}$ without measurement. The causality assumption makes this rewriting legitimate. Each inner expectation equals $1$ by the Jarzynski equality for detailed-balance Markov chains, giving $\sum_{y}P(y)=1$. Jensen's inequality yields the mean bound. Key sub-lemmas: the Jarzynski equality for time-inhomogeneous detailed-balanced chains (via the Crooks path-reversal identity or Feynman-Kac), the factorization of the path measure at the measurement time, and nonnegativity of mutual information.

## Sources

- [T. Sagawa and M. Ueda, Generalized Jarzynski equality under nonequilibrium feedback control, Phys. Rev. Lett. 104 (2010) 090602](https://doi.org/10.1103/PhysRevLett.104.090602)
- [T. Sagawa and M. Ueda, Second law of thermodynamics with discrete quantum feedback control, Phys. Rev. Lett. 100 (2008) 080403](https://doi.org/10.1103/PhysRevLett.100.080403)

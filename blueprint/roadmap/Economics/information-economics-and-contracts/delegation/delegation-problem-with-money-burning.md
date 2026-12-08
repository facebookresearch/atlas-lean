# Delegation problem with money burning

An agent privately observes a real state $\gamma$ with continuous distribution $F$ on $\Gamma = [\underline\gamma, \bar\gamma]$, where $\underline\gamma < \bar\gamma$, with continuous and strictly positive density $f$. Here $F$ is represented by a probability measure equal to Lebesgue measure restricted to $\Gamma$ with density $f$, so the density is normalized and the law is supported on $\Gamma$. An action $\pi$ is chosen from an interval $\Pi \subseteq \mathbb{R}$ with nonempty interior, $\inf \Pi = 0$ and $\bar\pi = \sup \Pi$ (possibly $+\infty$). The principal's welfare is $w(\gamma, \pi) - t$ and the agent's is $\gamma \pi + b(\pi) - t$, where $t \ge 0$ is money burned, which hurts both. The primitives satisfy:

1. $w$ is continuous on $\Gamma \times \Pi$;
2. for each $\gamma$, $w(\gamma, \cdot)$ is concave on $\Pi$ and twice differentiable on $(0, \bar\pi)$;
3. $b$ is strictly concave on $\Pi$ and twice differentiable on $(0, \bar\pi)$;
4. there is a twice differentiable $\pi_f : \Gamma \to (0, \bar\pi)$ with $\pi_f' > 0$ and $\pi_f(\gamma) \in \arg\max_{\pi \in \Pi}\{\gamma\pi + b(\pi)\}$ for every $\gamma$ (the agent's _flexible_ action);
5. $w_\pi$, the derivative of $w$ in $\pi$, is continuous on $\Gamma \times (0, \bar\pi)$.

Here $(0,\bar\pi)$ is represented by the interior of $\Pi$, including when $\Pi$ is unbounded. Twice differentiability means differentiability of the function and of its first derivative on the indicated set, without requiring continuity of the second derivative. State derivatives at the endpoints are derivatives within $\Gamma$; action derivatives on the open action domain are ordinary derivatives.

An _allocation_ is a pair $(\pi, t)$ of functions $\pi : \Gamma \to \Pi$, $t : \Gamma \to \mathbb{R}$. These are represented by real functions whose restrictions to $\Gamma$ matter, with action membership required at every state. _Problem (P)_ is to maximize

$$
\int_\Gamma \bigl[w(\gamma, \pi(\gamma)) - t(\gamma)\bigr]\, dF(\gamma)
$$

subject to incentive compatibility,

$$
\gamma \in \arg\max_{\tilde\gamma \in \Gamma}\{\gamma \pi(\tilde\gamma) + b(\pi(\tilde\gamma)) - t(\tilde\gamma)\}
$$

for all $\gamma$, and $t(\gamma) \ge 0$ for all $\gamma$. The problem _without money burning_ adds the constraint $t \equiv 0$.

We use the finite-expectation convention: the objective is defined exactly when its integrand is integrable on $\Gamma$ under $F$, including almost-everywhere measurability, and is undefined otherwise. This convention adds no constraint to the feasible set. A solution is a feasible allocation with a defined objective at least as large as every other defined feasible objective; no existence or attainment is asserted.

For $a < b$ in $\Gamma$, the _interval allocation with bounds_ _$a, b$_ has $t \equiv 0$ and $\pi(\gamma) = \pi_f(a)$ on $[\underline\gamma, a]$, $\pi_f(\gamma)$ on $(a, b)$, and $\pi_f(b)$ on $[b, \bar\gamma]$: the agent chooses freely from the interval $[\pi_f(a), \pi_f(b)]$. At every state the assigned action belongs to this permitted interval and maximizes the agent's action utility over it. It is a _cap_ when $a = \underline\gamma$.

## Expansion

Statement prerequisites:

None: the statement introduces every object it uses.

Proof prerequisites:

None: a definition has no proof.

## Sources

- M. Amador and K. Bagwell, "The theory of optimal delegation with an application to tariff caps", *Econometrica* 81(4) (2013), 1541–1599, <https://doi.org/10.3982/ecta9288>: Section 2 (setup, Assumption 1, Problem (P) and constraint (1)) and Definition 1. Read in the published version.

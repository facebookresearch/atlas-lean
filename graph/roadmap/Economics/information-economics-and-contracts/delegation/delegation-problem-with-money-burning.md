# Delegation problem with money burning

An agent privately observes a state $\gamma$ with continuous distribution $F$ on $\Gamma = [\underline\gamma, \bar\gamma]$, with continuous and strictly positive density $f$. An action $\pi$ is chosen from an interval $\Pi \subseteq \mathbb{R}$ with nonempty interior, $\inf \Pi = 0$ and $\bar\pi = \sup \Pi$ (possibly $+\infty$). The principal's welfare is $w(\gamma, \pi) - t$ and the agent's is $\gamma \pi + b(\pi) - t$, where $t \ge 0$ is money burned, which hurts both. The primitives satisfy:

1. $w$ is continuous on $\Gamma \times \Pi$;
2. for each $\gamma$, $w(\gamma, \cdot)$ is concave on $\Pi$ and twice differentiable on $(0, \bar\pi)$;
3. $b$ is strictly concave on $\Pi$ and twice differentiable on $(0, \bar\pi)$;
4. there is a twice differentiable $\pi_f : \Gamma \to (0, \bar\pi)$ with $\pi_f' > 0$ and $\pi_f(\gamma) \in \arg\max_{\pi \in \Pi}\{\gamma\pi + b(\pi)\}$ for every $\gamma$ (the agent's *flexible* action);
5. $w_\pi$, the derivative of $w$ in $\pi$, is continuous on $\Gamma \times (0, \bar\pi)$.

An *allocation* is a pair $(\pi, t)$ of functions $\pi : \Gamma \to \Pi$, $t : \Gamma \to \mathbb{R}$. *Problem (P)* is to maximize

$$
\int_\Gamma \bigl[w(\gamma, \pi(\gamma)) - t(\gamma)\bigr]\, dF(\gamma)
$$

subject to incentive compatibility,

$$
\gamma \in \arg\max_{\tilde\gamma \in \Gamma}\{\gamma \pi(\tilde\gamma) + b(\pi(\tilde\gamma)) - t(\tilde\gamma)\}
$$

for all $\gamma$, and $t(\gamma) \ge 0$ for all $\gamma$. The problem *without money burning* adds the constraint $t \equiv 0$.

For $a < b$ in $\Gamma$, the *interval allocation with bounds $a, b$* has $t \equiv 0$ and $\pi(\gamma) = \pi_f(a)$ on $[\underline\gamma, a]$, $\pi_f(\gamma)$ on $(a, b)$, and $\pi_f(b)$ on $[b, \bar\gamma]$: the agent chooses freely from the interval $[\pi_f(a), \pi_f(b)]$. It is a *cap* when $a = \underline\gamma$.

Without transfers, the principal can only restrict the agent's choice set or impose costly money burning; the delegation question is when simply restricting the agent to an interval is optimal.

## Depends on

None: the statement introduces every object it uses.

## Proof depends on

None: a definition has no proof.

## Sources

- M. Amador and K. Bagwell, "The theory of optimal delegation with an application to tariff caps", *Econometrica* 81(4) (2013), 1541–1599, <https://doi.org/10.3982/ecta9288>: Section 2 (setup, Assumption 1, Problem (P) and constraint (1)) and Definition 1. Read in the published version.

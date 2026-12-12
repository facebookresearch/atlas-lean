# Relational contracts with hidden information

In [relational contracts](relational-contracts-between-a-principal-and-an-agent.md), suppose the principal observes $e_t$ and $y_t$ but not $\theta_t$; $\mathcal E = [0, \bar e]$; $c$ is differentiable with $c_e, c_{ee} > 0$, $c_\theta \ge 0$, $c_{e\theta} > 0$ and $c_{\theta ee}, c_{\theta e\theta} \ge 0$; for each $\theta$, $S(e, \theta)$ is differentiable and concave in $e$ with an interior maximizer $e^{FB}(\theta)$; and $P$ is concave with a density $p$. Then an effort schedule $e(\theta)$ with expected surplus $s$ can be implemented by a stationary contract if and only if $e$ is non-increasing and

$$
\frac{\delta}{1 - \delta}(s - \bar s) \ge c(e(\underline\theta), \underline\theta) + \int_{\underline\theta}^{\bar\theta} c_\theta(e(\tilde\theta), \tilde\theta)\, d\tilde\theta.
$$

## Depends on

- [Stationary relational contracts are limited by dynamic enforcement](stationary-relational-contracts-are-limited-by-dynamic-enforcement.md)

## Proof depends on

None.

## Sources

- J. Levin, "Relational incentive contracts", *American Economic Review* 93(3) (2003), 835–857: Section III.A, the assumptions and Theorem 4, with the proof in the Appendix (Lemmas 2–3). The source's proof derives the condition from Theorem 3 by self-selection arguments.

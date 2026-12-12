# Fragility of subgame-perfect implementation

Aghion, Fudenberg, Holden, Kunimoto and Tercieux showed that the power of sequential mechanisms is fragile: if a finite mechanism keeps implementing a social choice function under every small perturbation of complete information, the function must be Maskin monotone, so Moore–Repullo mechanisms can fail under tiny uncertainty.

**Setting.** Use the framework of [subgame-perfect implementation](subgame-perfect-implementation.md) with a finite set of states $\Theta$, strict preferences given by von Neumann–Morgenstern utilities, with which agents evaluate their uncertainty about the state, a social choice function $f:\Theta\to A$ and a finite extensive-form mechanism $\Gamma$. An $\varepsilon$-perturbation is a finite common-prior type space with prior $\mu$ on $\Theta\times T$ and signal maps $s_i:T_i\to\Theta$ such that

$$
\mu\bigl\{(\theta,t):s_i(t_i)=\theta\ \text{for all }i\bigr\}\ge 1-\varepsilon .
$$

The mechanism implements $f$ robustly to information perturbations if for every sequence of $\varepsilon_k$-perturbations with $\varepsilon_k\to 0$ and every sequential equilibrium $\sigma^k$ of $\Gamma$ played on it, the probability that $\sigma^k$ yields $f(\theta)$ tends to one.

**Theorem (Aghion, Fudenberg, Holden, Kunimoto and Tercieux 2012).** If a finite mechanism implements $f$ in subgame-perfect equilibrium under complete information and does so robustly to information perturbations, then $f$ is Maskin monotone. In particular, a social choice function that is not Maskin monotone, such as those implemented by the Moore–Repullo mechanisms in their examples, cannot be implemented by any finite mechanism in a way that survives small perturbations.

## Depends on

- [Subgame-perfect implementation](subgame-perfect-implementation.md)

## Proof depends on

None.

## Expansion

- Suppose monotonicity fails at $(\theta,\theta')$, so every lower contour set of $f(\theta)$ weakly expands from $\theta$ to $\theta'$ while $f(\theta')\ne f(\theta)$.
- Build perturbations with correlated signals in which a type at $\theta'$ believes, with probability close to one, that the opponent believes the state may be $\theta$, and propagate these beliefs through the finitely many stages by backward induction.
- Show that a continuation play supporting $f(\theta)$ can be kept sequentially rational at $\theta'$. The lower contour sets of $f(\theta)$ control only deviations from the path; in subgames off the path this needs a separate argument with the off-path beliefs that the perturbations allow. Then a sequential equilibrium yields $f(\theta)$ at $\theta'$ with probability bounded away from zero.

## Sources

- [Aghion, Fudenberg, Holden, Kunimoto and Tercieux, Subgame-Perfect Implementation Under Information Perturbations, Quarterly Journal of Economics 127 (2012), 1843-1881](https://doi.org/10.1093/qje/qjs026)

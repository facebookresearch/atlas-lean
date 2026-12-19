# Bernheim conformity signaling

When people value the esteem attached to how others perceive their type and esteem peaks at an interior type, strong enough status concerns produce a central pool of types who conform to one standard while only extreme types separate.

**Setting.** Types $t\in[0,1]$ have a continuous density $f>0$. Each person chooses $x\in\mathbb{R}$ and gets

$$
U(x,t)=g(x-t)+\lambda\,\mathbb{E}\big[S(\tilde t)\mid x\big],
$$

where $\tilde t$ is distributed according to observers' equilibrium beliefs after $x$, $\lambda>0$, $g$ is $C^2$, strictly concave and symmetric with maximum at $0$, and $S$ is $C^2$, strictly concave, with unique maximizer $t_0\in(0,1)$.

**Theorem (Bernheim 1994).** There is $\bar\lambda>0$ such that for $\lambda>\bar\lambda$:

1. there exist central pooling equilibria: for some $0\le t_1<t_0<t_2\le1$, all types in $[t_1,t_2]$ choose a common standard $x_s$, and types outside $[t_1,t_2]$ choose distinct actions;
2. every equilibrium satisfying the D1 criterion is a central pooling equilibrium.

## Expansion

- Show that separating actions near $t_0$ cannot satisfy incentive compatibility when $\lambda$ is large, since types near $t_0$ would mimic $t_0$.
- Construct the pool around $t_0$ and separating branches outside it, each branch solving a Mailath-type differential equation.
- Apply D1 to off-path actions to rule out other pooling configurations.

## Depends on

None.

## Proof depends on

- [Mailath separating equilibria with a continuum of types](mailath-continuum-signaling.md)

## Sources

- [Bernheim (1994), A Theory of Conformity, Journal of Political Economy 102, 841–877](https://doi.org/10.1086/261957)

# Sanchez-Garduno-Maini theorem on sharp traveling waves of degenerate nonlinear-diffusion Fisher-KPP equations

Degenerate-diffusion Fisher–KPP equations have a minimal speed $c^*$ at which the traveling wave is unique and sharp, with compact support ahead, while every faster speed carries a smooth monotone front.

Let $D \in C^2([0, 1])$ with $D(0) = 0$, $D'(0) > 0$ and $D > 0$ on $(0, 1]$, and $g \in C^2([0, 1])$ with $g(0) = g(1) = 0$, $g > 0$ on $(0, 1)$, $g'(0) > 0$, $g'(1) < 0$. Consider $u_t = (D(u)u_x)_x + g(u)$ on $\mathbb{R}$ and traveling waves $u = U(x - ct)$, $c > 0$, with $0 \le U \le 1$, $U(-\infty) = 1$, $U(+\infty) = 0$.

**Theorem (Sánchez-Garduño–Maini 1994).** Under the hypotheses above there is $c^* > 0$ such that: no traveling wave exists for $0 < c < c^*$; for $c = c^*$ there is a unique (up to translation) wave, which is sharp, i.e. there is $\xi_0$ with $U(\xi) = 0$ for $\xi \ge \xi_0$, $U$ decreasing on $(-\infty, \xi_0)$ and

$$
\lim_{\xi \nearrow \xi_0} U'(\xi) = -\frac{c^*}{D'(0)} ;
$$

for every $c > c^*$ there is a positive, strictly decreasing smooth wave. The proof desingularizes the phase-plane system by the time change $d\tau = d\xi/D(U)$.

## Depends on

None.

## Proof depends on

- [Picard–Lindelöf theorem with an explicit existence interval](../../../../Analysis/ordinary-differential-equations/picard-iteration/picard-lindelof-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Phase-plane formulation and the desingularizing reparametrization
2. Heteroclinic connections and their monotone dependence on the speed
3. Identification of the sharp wave at the minimal speed

## Sources

- [F. Sanchez-Garduno and P. K. Maini, *Existence and uniqueness of a sharp travelling wave in degenerate non-linear diffusion Fisher-KPP equations*, J. Math. Biol. 33 (1994), 163-192](https://doi.org/10.1007/BF00160178)

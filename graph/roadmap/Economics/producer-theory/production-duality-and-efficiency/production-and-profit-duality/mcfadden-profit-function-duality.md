# McFadden profit function duality

A closed convex production set with free disposal and its profit function determine each other. Profit functions are exactly the proper, lower semicontinuous, sublinear functions of nonnegative prices, and the technology is recovered as the set of netputs never earning more than maximal profit.

**Setting.** A production set is a nonempty closed convex $Y\subseteq\mathbb{R}^n$ (netputs) with free disposal $Y-\mathbb{R}^n_+\subseteq Y$. Its profit function is

$$
\pi_Y(p)=\sup\{p\cdot y:y\in Y\}\in(-\infty,+\infty],\qquad p\in\mathbb{R}^n_+.
$$

A function $\pi:\mathbb{R}^n_+\to(-\infty,+\infty]$ is sublinear if $\pi(tp)=t\pi(p)$ for $t>0$ and $\pi(p+q)\le\pi(p)+\pi(q)$; it is proper if it is not identically $+\infty$.

**Theorem (McFadden 1978).**

1. $\pi_Y$ is proper, sublinear and lower semicontinuous on $\mathbb{R}^n_+$, with $\pi_Y(0)=0$, and

    $$
    Y=\{y\in\mathbb{R}^n:p\cdot y\le\pi_Y(p)\text{ for all }p\in\mathbb{R}^n_+\}.
    $$

2. Conversely, if $\pi$ is proper, sublinear and lower semicontinuous on $\mathbb{R}^n_+$, then $Y_\pi=\{y:p\cdot y\le\pi(p)\ \forall p\ge 0\}$ is a nonempty closed convex free-disposal set with $\pi_{Y_\pi}=\pi$.
3. The maps $Y\mapsto\pi_Y$ and $\pi\mapsto Y_\pi$ are mutually inverse bijections. If $\pi_Y$ is differentiable at $p\in\mathbb{R}^n_{++}$, then $\nabla\pi_Y(p)$ is the unique profit-maximizing netput (Hotelling's lemma).

## Expansion

- Free disposal forces any separating hyperplane between $Y$ and an outside point to have a nonnegative normal, giving the recovery formula in (1).
- Extend $\pi$ by $+\infty$ off $\mathbb{R}^n_+$; the extension is closed, proper and sublinear, hence the support function of $Y_\pi$, which proves (2).
- Uniqueness of support functions of closed convex sets gives the bijection; Hotelling's lemma follows from the subdifferential of a support function being the face of maximizers.

## Depends on

None.

## Proof depends on

None.

## Sources

- McFadden (1978), Cost, revenue, and profit functions, in Fuss and McFadden (eds), Production Economics: A Dual Approach to Theory and Applications, North-Holland; review record of the volume in The Scandinavian Journal of Economics (1979): [doi:10.2307/3439500](https://doi.org/10.2307/3439500)

# Antoniadou comparative statics for the consumer

Rewriting the consumer problem in the space of one good's quantity and wealth turns normality into a lattice comparative statics question. Increasing differences of the transformed objective then make demand for that good nondecreasing in wealth.

**Setting.** Two goods, prices $p_1,p_2>0$, and $U:\mathbb{R}^2_+\to\mathbb{R}$ continuous and nondecreasing in $x_2$. On the sublattice $L=\{(x_1,w): w\ge 0,\ 0\le x_1\le w/p_1\}$ of $\mathbb{R}^2$ define

$$
V(x_1,w)=U\Big(x_1,\frac{w-p_1x_1}{p_2}\Big).
$$

Let $D_1(w)$ be the set of good-1 quantities in utility-maximizing bundles at wealth $w$.

**Theorem (Antoniadou 2007).** If $V$ has increasing differences in $(x_1,w)$ on $L$, then $D_1(w)$ is nondecreasing in $w$ in the strong set order; with strictly increasing differences every selection is nondecreasing. If $U$ is twice continuously differentiable on $\mathbb{R}^2_{++}$, increasing differences holds on the interior whenever $p_2U_{12}-p_1U_{22}\ge 0$.

**Proof idea.** Since $U$ is nondecreasing in $x_2$, spending all remaining wealth on good 2 is optimal, so $D_1(w)=\operatorname{argmax}\{V(x_1,w): 0\le x_1\le w/p_1\}$. The feasible intervals rise with $w$ and $L$ is a sublattice, so Topkis's theorem applies; the cross-partial of $V$ is $(p_2U_{12}-p_1U_{22})/p_2^2$.

## Depends on

- [Shannon weak and strong comparative statics](shannon-weak-strong-mcs.md)
- [Utility-maximizing (Marshallian) demand](../../duality-of-expenditure-and-indirect-utility/is-marshallian-demand.md)

## Proof depends on

- [Shannon weak and strong comparative statics](shannon-weak-strong-mcs.md)

## Sources

- [Antoniadou (2007), Comparative Statics for the Consumer Problem, Economic Theory 31, 189–203](https://doi.org/10.1007/s00199-006-0088-4)

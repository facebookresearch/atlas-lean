# Samworth's regularity conditions for nearest neighbour regret

**Definition (Samworth, Section 2, (A.1)–(A.4)).** Let $d\ge 1$, $X\in\mathbb R^d$, and $Y\in\{1,2\}$. Write $\pi=\mathbb P(Y=1)\in(0,1)$, let $P_r$ be the law of $X$ conditional on $Y=r$, and put $\bar P=\pi P_1+(1-\pi)P_2$ and $\eta(x)=\mathbb P(Y=1\mid X=x)$. Fix a norm $\|\cdot\|$ on $\mathbb R^d$. Let $B_\delta(x)$ be its closed radius-$\delta$ ball centered at $x$, and let $a_d$ be the Lebesgue volume of $B_1(0)$. The conditions on the classification region $\mathcal R$ and the distribution are:

1. **(A.1)** The region $\mathcal R\subseteq\mathbb R^d$ is a compact $d$-dimensional manifold with boundary $\partial\mathcal R$.
2. **(A.2)** The set $\mathcal S=\{x\in\mathcal R:\eta(x)=1/2\}$ is nonempty. There are open sets $U_0$ containing $\mathcal S$ and $U$ containing $\mathcal R$ such that $\eta$ is continuous on $U\setminus U_0$ and the restrictions of $P_1$ and $P_2$ to $U_0$ have twice continuously differentiable Lebesgue densities $f_1$ and $f_2$.
3. **(A.3)** For some $\rho>0$, the moment $\int_{\mathbb R^d}\|x\|^\rho\,d\bar P(x)$ is finite. Also, for some $c,\delta_0>0$, $\bar P(B_\delta(x))\ge c a_d\delta^d$ for every $x\in\mathcal R$ and $0<\delta<\delta_0$.
4. **(A.4)** The gradient $\nabla\eta(x)$ is nonzero at every $x\in\mathcal S$. At every $x\in\mathcal S\cap\partial\mathcal R$, the differential of the restriction of $\eta$ to $\partial\mathcal R$ is also nonzero.

## Sources

- R. J. Samworth, *Optimal weighted nearest neighbour classifiers*, Annals of Statistics 40(5) (2012), Section 2, conditions (A.1)–(A.4) and the explanation of (A.4), pp. 2738–2739. <https://doi.org/10.1214/12-AOS1049>

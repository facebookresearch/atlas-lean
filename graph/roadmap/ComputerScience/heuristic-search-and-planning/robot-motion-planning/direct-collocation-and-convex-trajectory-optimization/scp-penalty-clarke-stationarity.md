# Constrained Clarke stationarity for an ℓ₁ dynamics penalty

Let $d,m$ be positive integers, let $O\subseteq\mathbb R^d$ be open and convex, and let $\mathcal C\subseteq O$ be nonempty and convex. Let $J_0:O\to\mathbb R$ be convex and continuously differentiable, let $h:O\to\mathbb R^m$ be continuously differentiable, and fix $\mu>0$. Set $J_\mu(z)=J_0(z)+\mu\|h(z)\|_1$, where $\|w\|_1=\sum_{i=1}^m|w_i|$. For $x\in\mathcal C$ and $v\in\mathbb R^d$, define the Clarke directional derivative and subdifferential by

$$
J_\mu^\circ(x;v)=\limsup_{y\to x,\ t\downarrow0}\frac{J_\mu(y+tv)-J_\mu(y)}{t},\qquad
\partial^{\mathrm{Cl}}J_\mu(x)=\{p\in\mathbb R^d:p\cdot v\le J_\mu^\circ(x;v)\text{ for every }v\in\mathbb R^d\}.
$$

In the limit, $t>0$ and both $y$ and $y+tv$ lie in $O$; the dot denotes the Euclidean inner product. The convex normal cone is $N_{\mathcal C}(x)=\{n\in\mathbb R^d:n\cdot(z-x)\le0\text{ for every }z\in\mathcal C\}$. The point $x$ is constrained Clarke stationary for $J_\mu$ on $\mathcal C$ if some $p\in\partial^{\mathrm{Cl}}J_\mu(x)$ satisfies $-p\in N_{\mathcal C}(x)$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Y. Mao, M. Szmuk, and B. Açıkmeşe, "Successive Convexification of Non-Convex Optimal Control Problems and Its Convergence Properties", Proceedings of the 2016 IEEE 55th Conference on Decision and Control (2016), 3636–3641, doi:10.1109/CDC.2016.7798816, arXiv:1608.05133v3, Section III, equation (14), and Section III-A, Definition 2, equations (15)–(18), and the definition of the stationary set following (18); finite-dimensional normal-cone form.

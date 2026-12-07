# Exact quasi-potential from orthogonal drift

This page concerns the quasi-potential of a Langevin equation with small additive noise, the quantity behind Waddington-type landscapes of cell fate. It asks what the quasi-potential is when the drift splits into a gradient part and a remainder that are everywhere orthogonal.

**Setting.** For a Langevin equation with additive noise

$$dx = f(x)\,dt + \sigma I_n\,dW_t, \qquad \sigma \to 0,$$

where $x \in \mathbb{R}^n$ is the state, $f : \mathbb{R}^n \to \mathbb{R}^n$ is the drift, $\sigma > 0$ is a small constant, $I_n$ is the $n \times n$ identity matrix and $W_t$ is an $n$-dimensional Wiener process, the Freidlin–Wentzell action of an absolutely continuous path $\varphi$ on $[0,T]$ is $S(\varphi) = \sigma^{-2}\int_0^T|\dot\varphi - f(\varphi)|^2dt$, and the **quasi-potential** relative to a stable fixed point $a$ (a point with $f(a) = 0$ to which all nearby trajectories of $\dot x = f(x)$ converge) is $Q_a(x) = \inf\{S(\varphi) : \varphi(0) = a,\ \varphi(T) = x,\ T > 0\}$.

**Decomposition.** Write $f = -\nabla U + f_U$, where $U : \mathbb{R}^n \to \mathbb{R}$ is twice continuously differentiable and the remaining part $f_U : \mathbb{R}^n \to \mathbb{R}^n$ of the drift is continuously differentiable. The decomposition is **orthogonal** if $\nabla U\cdot f_U = 0$ everywhere. The **adjoint dynamics** is $\dot\varphi = \nabla U(\varphi) + f_U(\varphi)$. The **adjoint basin** $\mathcal{B}_a$ of $a$ is the set of points $x$ for which the solution of the reversed adjoint dynamics $\dot y = -\nabla U(y) - f_U(y)$ with $y(0) = x$ exists for all $t \ge 0$ and satisfies $y(t) \to a$ as $t \to \infty$.

**Proposition.** If the decomposition is orthogonal, then for every $x \in \mathcal{B}_a$

$$Q_a(x) = \frac{4}{\sigma^2}\big(U(x) - U(a)\big),$$

the infimum being approached along solutions of $\dot\varphi = \nabla U + f_U$ leaving $a$ (along which $U$ increases), which take infinite time to leave the fixed point $a$: for $x \ne a$ the solution $\varphi(t) = y(-t)$, $t \le 0$, runs from $a$ at $t = -\infty$ to $x$ at $t = 0$, and its pieces on $[-T, 0]$, each joined to $a$ by a short straight segment, have actions that tend to $Q_a(x)$ as $T \to \infty$.

## Proof sketch

For any path $\varphi$ from $a$ to $x$, expanding $|\dot\varphi + \nabla U - f_U|^2 = |\dot\varphi - \nabla U - f_U|^2 + 4\nabla U\cdot\dot\varphi - 4\nabla U\cdot f_U$ and using orthogonality gives $S(\varphi) = \sigma^{-2}\int|\dot\varphi - \nabla U - f_U|^2dt + 4\sigma^{-2}(U(x) - U(a))$, so the action is at least $4\sigma^{-2}(U(x) - U(a))$. For $x \in \mathcal{B}_a$, the piece of the adjoint solution from $y(T)$ to $x$ has zero first term, so its action is $4\sigma^{-2}(U(x) - U(y(T)))$. The straight segment from $a$ to $y(T)$, run at unit speed, has action at most $\sigma^{-2}|y(T) - a|(1 + M)^2$, where $M$ bounds $|f|$ near $a$, and this tends to zero. Continuity of $U$ then gives the equality. Along adjoint solutions $\tfrac{d}{dt}U(\varphi) = |\nabla U|^2 \ge 0$. The hypothesis $x \in \mathcal{B}_a$ is needed: for $n = 1$, $f(x) = -x$, $U = 0$ and $f_U = f$ the decomposition is orthogonal, but $Q_0(x) = 2x^2/\sigma^2$ and $\mathcal{B}_0 = \{0\}$.

## Sources

- R. D. Brackston, A. Wynn and M. P. H. Stumpf, "Construction of quasipotentials for stochastic dynamical systems: An optimization approach", *Physical Review E* 98 (2018), 022136, <https://doi.org/10.1103/physreve.98.022136>. Preprint version: arXiv:1805.07273 (2018), Section 2, subsection "The quasi-potential", <https://doi.org/10.48550/arXiv.1805.07273>.

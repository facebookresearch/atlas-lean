# Hartman–Grobman theorem for local diffeomorphisms

Near a hyperbolic fixed point, a $C^1$ local diffeomorphism is topologically conjugate to its derivative there.

Let $U\subseteq\mathbb R^n$ be open with $0\in U$, and let $f:U\to\mathbb R^n$ be a $C^1$ map with $f(0)=0$ whose derivative $A=Df(0)$ is invertible and has no eigenvalue of modulus $1$ (so $f$ restricts to a diffeomorphism between neighbourhoods of $0$, and $0$ is a hyperbolic fixed point). Then there are $\delta>0$, with the closed ball $\overline B_\delta(0)$ contained in $U$, and a homeomorphism $\varphi:\mathbb R^n\to\mathbb R^n$ such that $\varphi(0)=0$, $\varphi-\mathrm{id}$ is bounded and

$$
f(\varphi(x))=\varphi(Ax)\qquad\text{for every }x\in\mathbb R^n\text{ with }|\varphi(x)|\le\delta .
$$

In particular $f$ and $A$ are conjugate by $\varphi$ on the neighbourhood $\varphi^{-1}(\overline B_\delta(0))$ of $0$. The conjugacy $\varphi$ is in general not differentiable.

## Depends on

- [Hyperbolic linear map](../stable-manifold-theorem/is-hyperbolic-linear.md)
- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Homeomorphism](../../../Topology/topological-spaces/homeomorphism.md)
- [Inverse function theorem](../../../Analysis/calculus-in-normed-spaces/inverse-function-theorem.md)

## Proof depends on

- [Intertwining maps with bounded displacement for Lipschitz perturbations of a hyperbolic linear map](intertwining-maps-for-lipschitz-perturbations-of-hyperbolic-maps.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=297), AMS Graduate Studies in Mathematics 140, author's preliminary version, §10.4, pp. 286–287, Theorem 10.4, (10.30)–(10.31), and its proof, which cuts $f-A$ off outside $\overline B_{2\delta}(0)$ with a smooth bump function, applies Lemma 9.7 (including its normalization $\varphi(0)=0$) and restricts to the points that $\varphi$ sends into $\overline B_\delta(0)$; the remark after the proof that $\varphi$ is in general not differentiable; hyperbolicity of a fixed point of a map, §10.2, p. 284.

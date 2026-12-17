# Hartman–Grobman theorem for flows

Near a hyperbolic equilibrium, the flow of a $C^1$ vector field is topologically conjugate to the flow of its linearization.

Let $M\subseteq\mathbb R^n$ be open with $0\in M$, let $f:M\to\mathbb R^n$ be $C^1$ with $f(0)=0$, and write $\Phi(t,y)$ for the value at time $t$ of the maximal solution of $\dot x=f(x)$ with $x(0)=y$. Suppose that the Jacobian matrix $A=Df(0)$ has no eigenvalue with zero real part (so $0$ is a hyperbolic equilibrium). Then there are $\delta>0$, with $\overline B_\delta(0)\subseteq M$, and a homeomorphism $\varphi:\mathbb R^n\to\mathbb R^n$ such that $\varphi-\mathrm{id}$ is bounded and the following holds for all $x\in\mathbb R^n$ and $t\in\mathbb R$: if $\varphi(e^{sA}x)\in\overline B_\delta(0)$ for every $s$ between $0$ and $t$, then $\Phi(t,\varphi(x))$ is defined and

$$
\Phi(t,\varphi(x))=\varphi\bigl(e^{tA}x\bigr).
$$

Thus $\varphi$ carries orbit segments of the linear flow $e^{tA}$ onto orbit segments of $\Phi$ for as long as the image stays in $\overline B_\delta(0)$.

## Depends on

- [Flow of a bounded linear operator](../../../Analysis/ordinary-differential-equations/one-parameter-groups-of-matrices/linear-flow.md)
- [Local flow](../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-and-flows/exists-mem-nhds-ioo-prod-subset-maximal.md)
- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Homeomorphism](../../../Topology/topological-spaces/homeomorphism.md)

## Proof depends on

- [Intertwining maps with bounded displacement for Lipschitz perturbations of a hyperbolic linear map](intertwining-maps-for-lipschitz-perturbations-of-hyperbolic-maps.md)
- [Uniqueness of bounded-displacement conjugacies to a hyperbolic linear map](uniqueness-of-bounded-displacement-conjugacies.md)
- [Gronwall inequality in integral form](../../../Analysis/ordinary-differential-equations/gronwall-inequality/gronwall-inequality-integral-form.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=275), AMS Graduate Studies in Mathematics 140, author's preliminary version, §9.3, pp. 264–266, Theorem 9.9, (9.34)–(9.35), and its proof: the vector field is replaced by one equal to $f$ on $\overline B_\delta(0)$ and to $A$ outside $\overline B_{2\delta}(0)$, Lemma 9.7 conjugates the time-one maps, and Corollary 9.8 shows that the same conjugacy works for every $t$; hyperbolic equilibria, §9.2, p. 255.

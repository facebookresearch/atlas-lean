# Return time to a transversal hypersurface

Let $\Phi$ be the local flow of a $C^k$ vector field $f$ on an open set $M\subseteq\mathbb R^n$, with $k\ge1$. Let $S:U\to\mathbb R$ be $C^k$ on an open set $U\subseteq M$. Its zero set $\Sigma$ is a hypersurface when $DS(z)\ne0$ on $\Sigma$. Suppose it is transversal to the field: $DS(z)[f(z)]\ne0$ for every $z\in\Sigma$.

If the trajectory from $x\in M$ meets $\Sigma$ at a time $T$ in its interval of existence, there are an open neighbourhood $V$ of $x$ and a $C^k$ function $\tau:V\to\mathbb R$ such that

$$
\tau(x)=T,\qquad \Phi(\tau(y),y)\in\Sigma\quad(y\in V).
$$

When $x$ is periodic and $T$ is its period, the local Poincaré map on the section sends $y\in V\cap\Sigma$ to $P_\Sigma(y)=\Phi(\tau(y),y)$.

## Depends on

- [Local flow](../../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-and-flows/exists-mem-nhds-ioo-prod-subset-maximal.md)
- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Is Periodic Orbit](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/is-periodic-orbit.md)

## Proof depends on

- [Implicit function theorem](../../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=208), AMS Graduate Studies in Mathematics 140, author's preliminary version, §6.4, p. 197, (6.23)–(6.25) and Lemma 6.9; §6.2, p. 188, standing hypotheses following (6.7).

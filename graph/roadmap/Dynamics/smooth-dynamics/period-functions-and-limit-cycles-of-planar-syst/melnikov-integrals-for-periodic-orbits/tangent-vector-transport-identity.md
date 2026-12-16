# Tangent-vector transport identity

Let $n\geq 1$, let $U\subset\mathbb{R}^n$ be open, let $f:U\to\mathbb{R}^n$ be $C^1$, and let $\Phi$ be the flow of $\dot x=f(x)$, so that for every $x\in U$, $\Phi(0,x)=x$ and $\frac{d}{dt}\Phi(t,x)=f(\Phi(t,x))$ wherever the solution through $x$ is defined. Fix $x_0\in U$ and let $I\subset\mathbb{R}$ be an open interval containing $0$ such that $\Phi(t,x_0)$ is defined and lies in $U$ for every $t\in I$. For $t\in I$ put $A(t)=Df(\Phi(t,x_0))$, and consider the first variational equation $\dot y=A(t)y$ on $I$ for $y\in\mathbb{R}^n$. For $t_0\in I$, let $\Pi_{x_0}(\cdot,t_0)$ be its principal matrix solution, so $\Pi_{x_0}(t_0,t_0)=\mathrm{Id}$ and $\frac{\partial}{\partial t}\Pi_{x_0}(t,t_0)=A(t)\Pi_{x_0}(t,t_0)$ for $t\in I$, where $\mathrm{Id}$ is the $n\times n$ identity matrix. Then for all $t,t_0\in I$,

$$
f(\Phi(t,x_0))=\Pi_{x_0}(t,t_0)f(\Phi(t_0,x_0)).
$$

In particular, $t\mapsto f(\Phi(t,x_0))$ solves $\dot y=A(t)y$ on $I$.

## Depends on

- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Jacobian matrix](../../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md)
- [Fundamental matrix of a linear system](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/fundamental-matrix-linear-system.md)

## Proof depends on

- [The derivative solves the variational equation](../../../../Analysis/ordinary-differential-equations/dependence-on-initial-data/has-deriv-at-fderiv-solutions-apply.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=327), AMS Graduate Studies in Mathematics 140, author's preliminary version, §12.2, p. 316, Lemma 12.1, (12.6).

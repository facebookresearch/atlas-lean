# Continuing a periodic point on a transverse section

Let $U\subseteq\mathbb R^n$ and $\Lambda\subseteq\mathbb R^m$ be open, with $0\in\Lambda$, and let $f:U\times\Lambda\to\mathbb R^n$ be $C^k$ in both variables together, for integers $n\ge2$, $m\ge1$ and $k\ge1$. Suppose $\dot x=f(x,0)$ has a nonconstant periodic solution through $x_0$ of least period $T>0$. Fix a local $C^k$ section $\Sigma$ through $x_0$ transverse to the field. Write $R(y,\lambda)$ for the return of $y\in\Sigma$ to this section at a time near $T$ for $\dot x=f(x,\lambda)$. Suppose every complex eigenvalue of the section derivative $D_yR(x_0,0)$ has modulus different from one.

There are an open neighbourhood $V\subseteq\Lambda$ of zero and a $C^k$ map $x_0(\cdot):V\to\Sigma$ with

$$
x_0(0)=x_0,\qquad R(x_0(\lambda),\lambda)=x_0(\lambda)\quad(\lambda\in V).
$$

Thus $x_0(\lambda)$ lies on a periodic orbit of the perturbed field. The return time is evaluated at the moving point; it is not prescribed to be $T$.

## Depends on

- [Euclidean state space](../e.md)
- [Periodic orbit of an autonomous field](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/is-periodic-orbit.md)
- [Return time to a transversal hypersurface](../../period-functions-and-limit-cycles-of-planar-syst/melnikov-integrals-for-periodic-orbits/return-time-to-a-transversal-hypersurface.md)
- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Hyperbolic linear map](../is-hyperbolic-linear.md): use coordinates on the section, of dimension $n-1$.

## Proof depends on

- [Smooth dependence on initial data](../../../../Analysis/ordinary-differential-equations/dependence-on-initial-data/cont-diff-on-solutions.md): include the parameter as a state variable with $\dot\lambda=0$.
- [Return time to a transversal hypersurface](../../period-functions-and-limit-cycles-of-planar-syst/melnikov-integrals-for-periodic-orbits/return-time-to-a-transversal-hypersurface.md)
- [Implicit function theorem on open product neighbourhoods](../../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/exists-unique-implicit-graph.md)

## Sources

- Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, AMS Graduate Studies in Mathematics 140 (2012), [author's preliminary version, §12.2, Lemma 12.7 and proof, p. 319](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=330), for continuation on the section; [§6.4, Lemma 6.9 and (6.23)–(6.25), p. 197](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=208), for the return map, and [§2.4, Theorem 2.11 and proof, pp. 47–48](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=58), for the parameter as a constant state variable.

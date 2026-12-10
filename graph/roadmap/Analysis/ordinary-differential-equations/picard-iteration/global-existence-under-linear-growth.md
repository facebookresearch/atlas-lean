# Global existence of solutions under a linear growth bound

Let $f : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}^n$ be continuous, write $|\cdot|$ for the Euclidean norm, and suppose that for every $T > 0$ there are real constants $M(T)$ and $L(T)$ with

$$|f(t, x)| \le M(T) + L(T) |x| \qquad \text{for all } (t, x) \in [-T, T] \times \mathbb{R}^n.$$

Then for every $(t_0, x_0) \in \mathbb{R} \times \mathbb{R}^n$, all solutions of $\dot x = f(t, x)$, $x(t_0) = x_0$ are defined for all $t \in \mathbb{R}$: every solution on an open interval containing $t_0$ is the restriction of a solution defined on all of $\mathbb{R}$.

## Proof depends on

- [Generalized Gronwall inequality](generalized-gronwall-inequality.md): bounds $|x(t)|$ on $[t_0 - T, t_0 + T]$.
- [Cauchy–Peano existence theorem](../cauchy-peano-exists.md): local solutions used to extend a bounded solution past a finite endpoint.

## Related topics

- [Global existence and uniqueness for globally Lipschitz ODEs](../maximal-solutions-and-global-existence/ode-global-exists-of-global-lipschitz.md)
- [Solutions of locally Lipschitz ODEs that leave every compact set](../maximal-solutions-and-global-existence/ode-maximal-solution-exit-compact.md)

## Sources

- G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in Mathematics 140, American Mathematical Society, 2012; author's preliminary version, made available with the publisher's permission, <https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf>, Section 2.6, Theorem 2.17, (2.66), p. 53 of that copy.

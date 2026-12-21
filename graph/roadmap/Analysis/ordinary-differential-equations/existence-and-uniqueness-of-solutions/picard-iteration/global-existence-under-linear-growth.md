# Global existence of solutions under a linear growth bound

Let $f : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}^n$ be continuous, write $|\cdot|$ for the Euclidean norm, and suppose that for every $T > 0$ there are real constants $M(T)$ and $L(T)$ with

$$|f(t, x)| \le M(T) + L(T) |x| \qquad \text{for all } (t, x) \in [-T, T] \times \mathbb{R}^n.$$

Then for every $(t_0, x_0) \in \mathbb{R} \times \mathbb{R}^n$, all solutions of $\dot x = f(t, x)$, $x(t_0) = x_0$ are defined for all $t \in \mathbb{R}$: every solution on an open interval containing $t_0$ is the restriction of a solution defined on all of $\mathbb{R}$.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../../../function-spaces/sobolev-embedding-theorem/e.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Generalized Gronwall inequality](generalized-gronwall-inequality.md): via its inhomogeneous constant-coefficient consequence (2.38), used in the proof of Theorem 2.17.
- [Cauchy–Peano existence theorem](../cauchy-peano-exists.md): supplies local existence at the endpoint in Lemma 2.14, used through the compact continuation criterion of Corollary 2.15.
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md): the bounded Euclidean trajectory lies in a compact ball.

## Related topics

- [Global existence and uniqueness for globally Lipschitz ODEs](../maximal-solutions-and-global-existence/ode-global-exists-of-global-lipschitz.md)
- [Solutions of locally Lipschitz ODEs that leave every compact set](../maximal-solutions-and-global-existence/ode-maximal-solution-exit-compact.md)

## Sources

- G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in Mathematics 140, American Mathematical Society, 2012; author's preliminary version, made available with the publisher's permission, <https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf>, Section 2.6, Theorem 2.17, (2.66), p. 53 of that copy.

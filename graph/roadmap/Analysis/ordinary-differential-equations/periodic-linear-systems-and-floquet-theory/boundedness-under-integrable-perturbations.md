# Boundedness of linear systems under integrable perturbations

Let $n \ge 1$, let $A, B : [0, \infty) \to \mathbb R^{n \times n}$ be [continuous](../../../Topology/topological-spaces/continuous-map.md), and let $\Pi_A$ and $\Pi_{A + B}$ be the [principal matrix solutions](../linear-systems-and-fundamental-matrices/fundamental-matrix-linear-system.md) of $\dot x = A(t) x$ and $\dot x = (A(t) + B(t)) x$. Write $\|\cdot\|$ for the induced Euclidean [operator norm](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md) on $\mathbb R^{n \times n}$. Suppose there exist constants $C > 0$ and $t_0 \ge 0$ such that

$$\|\Pi_A(t, s)\| \le C \quad (t \ge s \ge t_0), \qquad \int_0^\infty \|B(t)\|\, dt < \infty.$$

Then there exists a constant $D > 0$ such that

$$\|\Pi_{A + B}(t, 0)\| \le D \qquad \text{for every } t \ge 0.$$

## Depends on

- [Continuous map](../../../Topology/topological-spaces/continuous-map.md)
- [Fundamental matrix of a linear system](../linear-systems-and-fundamental-matrices/fundamental-matrix-linear-system.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Proof depends on

- [The operator norm is submultiplicative](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/operator-norm-submultiplicative.md)
- [Variation of constants for time-varying linear systems](../linear-systems-and-fundamental-matrices/variation-of-parameters-time-varying.md)
- [Gronwall inequality in integral form](../existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md)
- [Compact subset](../../../Topology/compactness/compact-subsets/compact-subset.md)

## Expansion

- Prove that for every $t \ge t_0$, every solution $x$ of $\dot x = (A(t) + B(t)) x$ satisfies $x(t) = \Pi_A(t, t_0) x(t_0) + \int_{t_0}^t \Pi_A(t, s) B(s) x(s)\, ds$ ([Variation of constants for time-varying linear systems](../linear-systems-and-fundamental-matrices/variation-of-parameters-time-varying.md)).
- Prove that for every $t \ge t_0$, $|x(t)| \le C |x(t_0)| + \int_{t_0}^t C \|B(s)\| |x(s)|\, ds$ (stated without proof in Teschl, 2012, Section 3.7, proof of Theorem 3.23, p. 100).
- Prove that for every $t \ge t_0$, $|x(t)| \le C |x(t_0)| \exp\bigl(C \int_{t_0}^\infty \|B(s)\|\, ds\bigr)$ (stated without proof in Teschl, 2012, Section 3.7, proof of Theorem 3.23, p. 100).
- Prove that $\|\Pi_{A + B}(t, 0)\|$ is bounded on the [compact](../../../Topology/compactness/compact-subsets/compact-subset.md) interval $[0, t_0]$ (stated without proof in Teschl, 2012, Section 3.4, Equation (3.87), p. 82).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), Graduate Studies in Mathematics 140, AMS, 2012, Section 3.7, Theorem 3.23, Equations (3.158)–(3.160), pp. 99–100, and Section 2.4, Lemma 2.7, Equation (2.36), p. 42; read in the author's preliminary version posted with the permission of the AMS (preface dated April 2012), SHA-256 362433156525216abf596c17ce843204510e96d57afa4284a37c7aa5a9ffc36e.

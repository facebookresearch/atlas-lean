# Exponential decay of linear systems under small bounded perturbations

Let $n \ge 1$, let $A, B : [0, \infty) \to \mathbb R^{n \times n}$ be [continuous](../../../Topology/topological-spaces/continuous-map.md), and let $\Pi_A$ and $\Pi_{A + B}$ be the [principal matrix solutions](../linear-systems-and-fundamental-matrices/fundamental-matrix-linear-system.md) of $\dot x = A(t) x$ and $\dot x = (A(t) + B(t)) x$. Write $\|\cdot\|$ for the induced Euclidean [operator norm](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md) on $\mathbb R^{n \times n}$. Suppose there exist constants $C, \alpha > 0$, $b_0 \ge 0$, and $t_0 \ge 0$ such that

$$\|\Pi_A(t, s)\| \le C e^{-\alpha(t - s)} \quad (t \ge s \ge t_0), \qquad \|B(t)\| \le b_0 \quad (t \ge t_0),$$

with $b_0 C < \alpha$. Then there exists a constant $D > 0$ such that

$$\|\Pi_{A + B}(t, s)\| \le D e^{-(\alpha - b_0 C)(t - s)} \qquad \text{for all } t \ge s \ge 0.$$

## Depends on

- [Continuous map](../../../Topology/topological-spaces/continuous-map.md)
- [Fundamental matrix of a linear system](../linear-systems-and-fundamental-matrices/fundamental-matrix-linear-system.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Proof depends on

- [The operator norm is submultiplicative](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/operator-norm-submultiplicative.md)
- [Variation of constants for time-varying linear systems](../linear-systems-and-fundamental-matrices/variation-of-parameters-time-varying.md)
- [Gronwall inequality in integral form](../existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md)

## Expansion

- Prove that every solution $x$ of $\dot x = (A(t) + B(t)) x$ satisfies $x(t) = \Pi_A(t, s) x(s) + \int_s^t \Pi_A(t, r) B(r) x(r)\, dr$ for all $t, s \ge 0$ (Teschl, 2012, Section 3.7, proof of Theorem 3.20, p. 98).
- Prove that for $t \ge s \ge t_0$, $y(t) = |x(t)| e^{\alpha(t - s)}$ satisfies $y(t) \le C |x(s)| + \int_s^t C b_0 y(r)\, dr$ (Teschl, 2012, Section 3.7, proof of Theorem 3.20, p. 98).
- Prove that for $t \ge s \ge t_0$, $|x(t)| \le C |x(s)| e^{-(\alpha - C b_0)(t - s)}$ (Teschl, 2012, Section 3.7, proof of Theorem 3.20, p. 98).
- Prove that for $0 \le s \le t \le t_0$ with $\beta = \max_{0 \le r \le t_0} \|A(r) + B(r)\|$, $\|\Pi_{A + B}(t, s)\| \le e^{\beta(t - s)}$ (stated without proof in Teschl, 2012, Section 3.4, Equation (3.87), p. 82).
- Prove that for $0 \le s \le t_0 \le t$, $\Pi_{A + B}(t, s) = \Pi_{A + B}(t, t_0) \Pi_{A + B}(t_0, s)$ (Teschl, 2012, Section 3.4, Equation (3.88), p. 82).
- Prove that with $D = C e^{(\beta + \alpha - C b_0) t_0}$, $\|\Pi_{A + B}(t, s)\| \le D e^{-(\alpha - C b_0)(t - s)}$ for all $t \ge s \ge 0$ (Teschl, 2012, Section 3.7, proof of Theorem 3.20, p. 98).

## Sources

- Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, author's preliminary online version of the American Mathematical Society edition (Graduate Studies in Mathematics 140, 2012), <https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf> (PDF of 4 December 2013, SHA-256 362433156525216abf596c17ce843204510e96d57afa4284a37c7aa5a9ffc36e): §3.7, Theorem 3.20 and its proof, Equations (3.150)–(3.152), pp. 97–98, and §3.4, Equations (3.87)–(3.88), p. 82.

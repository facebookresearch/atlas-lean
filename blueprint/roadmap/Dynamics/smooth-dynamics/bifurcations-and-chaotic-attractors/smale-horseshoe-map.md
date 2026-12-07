# Smale horseshoe map and maximal invariant set

An affine Smale horseshoe is a diffeomorphism $F$ of a planar region containing the unit square $S = [0, 1]^2$ that maps two disjoint horizontal strips $H_0, H_1 \subset S$ affinely onto two disjoint vertical strips $V_0, V_1 \subset S$ with uniform vertical expansion $\lambda > 2$ and uniform horizontal contraction $0 < \mu < 1/2$.

## Definition

Fix constants $\lambda > 2$ and $0 < \mu < 1/2$, together with two disjoint closed horizontal strips $H_0 = [0, 1] \times I_0$ and $H_1 = [0, 1] \times I_1$ inside $S = [0, 1]^2$, each of vertical height $1/\lambda$, and two disjoint closed vertical strips $V_0 = J_0 \times [0, 1]$ and $V_1 = J_1 \times [0, 1]$ inside $S$, each of horizontal width $\mu$. A $C^1$ diffeomorphism $F : \mathbb{R}^2 \to \mathbb{R}^2$ (or onto a planar disk containing $S$) is an **affine Smale horseshoe map** if:

1. For each $i \in \{0, 1\}$, $F(H_i) = V_i$ and the restriction $F|_{H_i}$ is affine with constant diagonal Jacobian

    $$
    DF|_{H_i} = \begin{pmatrix} \pm \mu & 0 \\ 0 & \pm \lambda \end{pmatrix} \qquad (i \in \{0, 1\}),
    $$

    where the signs are fixed on each strip (preserving orientation on $H_0$ and reversing both axes on $H_1$, or preserving orientation on both).

2. The remaining points $S \setminus (H_0 \cup H_1)$ are mapped by $F$ strictly outside $S$, and $F(S) \cap S = V_0 \cup V_1$, $F^{-1}(S) \cap S = H_0 \cup H_1$.

The **maximal invariant set** of $F$ in $S$ is the compact $F$-invariant set

$$
\Lambda = \bigcap_{n \in \mathbb{Z}} F^n(S).
$$

## Depends on

None. The affine horseshoe is defined directly on the unit square $[0, 1]^2$.

## Proof depends on

None.

## Sources

- S. Smale, ["Differentiable dynamical systems"](https://doi.org/10.1090/S0002-9904-1967-11798-1), *Bulletin of the American Mathematical Society* 73 (1967), no. 6, 747–817, Section I.5 (the horseshoe diffeomorphism).
- A. Katok and B. Hasselblatt, [*Introduction to the Modern Theory of Dynamical Systems*](https://doi.org/10.1017/CBO9780511809187), Cambridge University Press, 1995, Section 2.5 (hyperbolic sets and the linear horseshoe).
- J. Guckenheimer and P. Holmes, [*Nonlinear Oscillations, Dynamical Systems, and Bifurcations of Vector Fields*](https://doi.org/10.1007/978-1-4612-1140-2), Springer, 1983, Section 5.1.

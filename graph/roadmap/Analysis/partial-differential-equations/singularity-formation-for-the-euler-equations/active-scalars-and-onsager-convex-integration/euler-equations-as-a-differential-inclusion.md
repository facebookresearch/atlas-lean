# Euler equations as a differential inclusion

The incompressible Euler equations can be split into a linear conservation law and a pointwise nonlinear constraint. This page answers when bounded fields that solve such a linear system together with the constraint are the same thing as weak solutions of the Euler equations.

**Setting.** Let $n \ge 2$. Let $\mathcal{S}_0^n$ be the space of symmetric trace-free $n \times n$ matrices, and let $I_n$ be the $n \times n$ identity matrix. For $v \in \mathbb{R}^n$, $|v|$ is its Euclidean norm and $v \otimes v$ is the $n \times n$ matrix with entries $v_i v_j$. For a matrix field $u$, $\operatorname{div} u$ is the vector field with components $\sum_j \partial_{x_j} u_{ij}$. A vector field $v$ and a scalar field $p$ on $\mathbb{R}^n_x \times \mathbb{R}_t$ solve the incompressible Euler equations distributionally if

$$
\partial_t v + \operatorname{div}(v \otimes v) + \nabla p = 0, \qquad \operatorname{div} v = 0
$$

hold in the sense of distributions.

**Lemma.** Let $n \ge 2$. Bounded fields $(v, u, q) \in L^\infty(\mathbb{R}^n_x \times \mathbb{R}_t; \mathbb{R}^n \times \mathcal{S}_0^n \times \mathbb{R})$ solve the linear conservation system

$$
\partial_t v + \operatorname{div} u + \nabla q = 0, \qquad \operatorname{div} v = 0
$$

distributionally together with $u = v \otimes v - \frac{1}{n}|v|^2 I_n$ a.e. if and only if $u$ has this form and $v$, $p := q - \frac{1}{n}|v|^2$ solve the incompressible Euler equations distributionally.

## Depends on

None.

## Proof depends on

None.

## Sources

- C. De Lellis and L. Székelyhidi Jr., *The Euler equations as a differential inclusion*, Ann. of Math. (2) 170(3) (2009), 1417–1436, Section 2, Lemma 2.1, [DOI:10.4007/annals.2009.170.1417](https://doi.org/10.4007/annals.2009.170.1417).

# Euler–Reynolds system

Convex-integration schemes for Onsager's conjecture approximate Euler solutions by velocity–pressure pairs that solve the incompressible Euler equations up to an error given by a stress tensor. This page defines the system those approximations solve on the three-dimensional torus.

**Setting.** $\mathbb{T}^3$ is the three-dimensional flat torus and $T > 0$ is a final time. $v$ is a vector field, $p$ a scalar field and $\mathring{R}$ a $3 \times 3$ matrix field on $\mathbb{T}^3 \times [0, T]$. $v \otimes v$ is the matrix field with entries $v_i v_j$. For a matrix field $M$, $\operatorname{div} M$ is the vector field with components $\sum_j \partial_{x_j} M_{ij}$, and $\operatorname{tr} M$ is its trace. $\mathring{R}$ is called the Reynolds stress.

**Definition.** On $\mathbb{T}^3 \times [0, T]$, a smooth triple $(v, p, \mathring{R})$ with symmetric matrix field $\mathring{R}$ solves the **Euler–Reynolds system** if

$$
\partial_t v + \operatorname{div}(v \otimes v) + \nabla p = \operatorname{div} \mathring{R}, \qquad \operatorname{div} v = 0, \qquad \operatorname{tr} \mathring{R} = 0, \qquad \int_{\mathbb{T}^3} p(x, t) \, dx = 0.
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- T. Buckmaster, C. De Lellis, L. Székelyhidi Jr., and V. Vicol, *Onsager's conjecture for admissible weak solutions*, Commun. Pure Appl. Math. 72(2) (2019), 229–274, Section 2.1, Eqs. (2.2)–(2.4), [DOI:10.1002/cpa.21781](https://doi.org/10.1002/cpa.21781).

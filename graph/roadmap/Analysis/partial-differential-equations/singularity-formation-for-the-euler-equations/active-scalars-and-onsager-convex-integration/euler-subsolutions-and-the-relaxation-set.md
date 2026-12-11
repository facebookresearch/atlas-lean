# Euler subsolutions and the relaxation set

Convex integration for the incompressible Euler equations starts from subsolutions: smooth solutions of a linear conservation system whose values lie in a relaxed set. This page defines the constitutive set of unit-speed states, its open relaxation, and the subsolution set built from them.

**Setting.** Let $n \ge 2$. Let $\mathcal{S}_0^n$ be the space of symmetric trace-free $n \times n$ matrices, $I_n$ the $n \times n$ identity matrix, and $\mathbb{S}^{n-1}$ the unit sphere of $\mathbb{R}^n$. For $v \in \mathbb{R}^n$, $v \otimes v$ is the $n \times n$ matrix with entries $v_i v_j$. For a matrix field $u$, $\operatorname{div} u$ is the vector field with components $\sum_j \partial_{x_j} u_{ij}$. The linear system is the linear conservation system

$$
\partial_t v + \operatorname{div} u + \nabla q = 0, \qquad \operatorname{div} v = 0
$$

for fields $(v, u, q)$ on $\mathbb{R}^n_x \times \mathbb{R}_t$ with values in $\mathbb{R}^n \times \mathcal{S}_0^n \times \mathbb{R}$. For a set $A$, $A^{\mathrm{co}}$ is its convex hull and $\operatorname{int} A$ its interior; $K^{\mathrm{co}} \times [-1, 1]$ is a subset of $\mathbb{R}^n \times \mathcal{S}_0^n \times \mathbb{R}$, the last factor holding the value of $q$. A field is supported in $\Omega \subset \mathbb{R}^n_x \times \mathbb{R}_t$ if it vanishes outside a compact subset of $\Omega$.

**Definition.** For unit-speed weak solutions, defining the constitutive set and open relaxation set

$$
K := \left\{ (v, u) \in \mathbb{S}^{n-1} \times \mathcal{S}_0^n : u = v \otimes v - \frac{1}{n} I_n \right\}, \qquad U := \operatorname{int}\left( K^{\mathrm{co}} \times [-1, 1] \right),
$$

smooth solutions of the linear system supported in a bounded open space-time domain $\Omega$ and taking values in $U$ form the subsolution set $X_0$ of Section 4.2 (with $0 \in U$ by Lemma 4.2).

## Depends on

None.

## Proof depends on

None.

## Sources

- C. De Lellis and L. Székelyhidi Jr., *The Euler equations as a differential inclusion*, Ann. of Math. (2) 170(3) (2009), 1417–1436, Section 4 (Section 4.2, Lemma 4.2), [DOI:10.4007/annals.2009.170.1417](https://doi.org/10.4007/annals.2009.170.1417).

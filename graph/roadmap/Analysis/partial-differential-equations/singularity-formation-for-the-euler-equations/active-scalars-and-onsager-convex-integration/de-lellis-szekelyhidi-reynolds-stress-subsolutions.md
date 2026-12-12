# De Lellis–Székelyhidi Euler–Reynolds system and convex-integration subsolutions

Reformulating the incompressible Euler equations as a linear conservation law coupled to a pointwise constitutive inclusion—or as the Euler–Reynolds system with a symmetric trace-free Reynolds stress tensor—provides the subsolution framework for convex integration.

1. **Differential inclusion and subsolution set (De Lellis–Székelyhidi 2009, Section 2, Lemma 2.1, and Section 4):** For $n \ge 2$, let $\mathcal{S}_0^n$ be the space of symmetric trace-free $n \times n$ matrices. Bounded fields $(v, u, q) \in L^\infty(\mathbb{R}^n_x \times \mathbb{R}_t; \mathbb{R}^n \times \mathcal{S}_0^n \times \mathbb{R})$ solve the linear conservation system

$$
\partial_t v + \operatorname{div} u + \nabla q = 0, \qquad \operatorname{div} v = 0
$$

distributionally together with $u = v \otimes v - \frac{1}{n}|v|^2 I_n$ a.e. if and only if $u$ has this form and $v$, $p := q - \frac{1}{n}|v|^2$ solve the incompressible Euler equations distributionally. For unit-speed weak solutions, defining the constitutive set and open relaxation set

$$
K := \left\{ (v, u) \in \mathbb{S}^{n-1} \times \mathcal{S}_0^n : u = v \otimes v - \frac{1}{n} I_n \right\}, \qquad U := \operatorname{int}\left( K^{\mathrm{co}} \times [-1, 1] \right),
$$

smooth solutions of the linear system supported in a bounded open space-time domain $\Omega$ and taking values in $U$ form the subsolution set $X_0$ of Section 4.2 (with $0 \in U$ by Lemma 4.2).

2. **Euler–Reynolds system (Buckmaster–De Lellis–Székelyhidi–Vicol 2019, Section 2.1, Eqs. (2.2)–(2.4)):** On $\mathbb{T}^3 \times [0, T]$, a smooth triple $(v, p, \mathring{R})$ with symmetric matrix field $\mathring{R}$ solves the **Euler–Reynolds system** if

$$
\partial_t v + \operatorname{div}(v \otimes v) + \nabla p = \operatorname{div} \mathring{R}, \qquad \operatorname{div} v = 0, \qquad \operatorname{tr} \mathring{R} = 0, \qquad \int_{\mathbb{T}^3} p(x, t) \, dx = 0.
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- C. De Lellis and L. Székelyhidi Jr., *The Euler equations as a differential inclusion*, Ann. of Math. (2) 170(3) (2009), 1417–1436, Section 2 (Lemma 2.1) and Section 4 (Lemma 4.2), [DOI:10.4007/annals.2009.170.1417](https://doi.org/10.4007/annals.2009.170.1417).
- T. Buckmaster, C. De Lellis, L. Székelyhidi Jr., and V. Vicol, *Onsager's conjecture for admissible weak solutions*, Commun. Pure Appl. Math. 72(2) (2019), 229–274, Section 2.1, Eqs. (2.2)–(2.4), [DOI:10.1002/cpa.21781](https://doi.org/10.1002/cpa.21781).

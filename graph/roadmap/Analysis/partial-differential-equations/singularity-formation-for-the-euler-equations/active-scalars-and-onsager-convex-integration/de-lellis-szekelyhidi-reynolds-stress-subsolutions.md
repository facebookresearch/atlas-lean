# De Lellis–Székelyhidi Euler–Reynolds system and convex-integration subsolutions

Reformulating the incompressible Euler equations as a linear conservation law coupled to a pointwise constitutive inclusion—or as the Euler–Reynolds system with a symmetric trace-free Reynolds stress tensor—provides the subsolution framework for convex integration. The first form is on other pages: the [Euler equations as a differential inclusion](euler-equations-as-a-differential-inclusion.md), the [open relaxation](open-relaxation-of-the-unit-speed-constraint.md) of the constraint for unit speed, and the [subsolution set](subsolution-set-of-the-euler-equations.md). This page defines the second.

**Euler–Reynolds system.** Let $T > 0$ and $\mathbb{T}^3 = \mathbb{R}^3 / \mathbb{Z}^3$. Let $v$, $p$ and $\mathring{R}$ be functions on $\mathbb{T}^3 \times [0, T]$ with values in $\mathbb{R}^3$, in $\mathbb{R}$ and in the real $3 \times 3$ matrices, all smooth up to the times $0$ and $T$. The triple $(v, p, \mathring{R})$ solves the **Euler–Reynolds system** if $\mathring{R}$ is symmetric everywhere and

$$
\partial_t v + \operatorname{div}(v \otimes v) + \nabla p = \operatorname{div} \mathring{R}, \qquad \operatorname{div} v = 0, \qquad \operatorname{tr} \mathring{R} = 0, \qquad \int_{\mathbb{T}^3} p(x, t) \, dx = 0 \quad (t \in [0, T]).
$$

So $\mathring{R}$ takes values in the space of [symmetric trace-free matrices](symmetric-trace-free-matrices.md). The divergence of a matrix field is $(\operatorname{div} \mathring{R})_i = \sum_j \partial_j \mathring{R}_{ij}$. Smoothness and the derivatives in $x$ are those of the periodic lifts to $\mathbb{R}^3$, and the derivatives in $t$ are one-sided at $0$ and $T$.

As a definition, the condition takes any real $T$. For $T = 0$ the first equation asks nothing, and for $T < 0$ every triple satisfies the condition.

## Sources

- C. De Lellis and L. Székelyhidi Jr., *The Euler equations as a differential inclusion*, Ann. of Math. (2) 170(3) (2009), 1417–1436, Section 2 (Lemma 2.1) and Section 4 (Lemma 4.2), [DOI:10.4007/annals.2009.170.1417](https://doi.org/10.4007/annals.2009.170.1417).
- T. Buckmaster, C. De Lellis, L. Székelyhidi Jr., and V. Vicol, *Onsager's conjecture for admissible weak solutions*, Commun. Pure Appl. Math. 72(2) (2019), 229–274, Section 2.1, Eqs. (2.2)–(2.4), [DOI:10.1002/cpa.21781](https://doi.org/10.1002/cpa.21781).

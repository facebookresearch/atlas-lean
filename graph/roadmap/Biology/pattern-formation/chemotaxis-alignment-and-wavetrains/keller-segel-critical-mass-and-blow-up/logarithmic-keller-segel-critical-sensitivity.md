# Critical sensitivity threshold for parabolic-parabolic logarithmic Keller-Segel chemotaxis

For the fully parabolic Keller–Segel system with logarithmic sensitivity on bounded planar and higher-dimensional domains, it is open whether there exists a finite sensitivity $\chi$ beyond which some admissible initial data produce unbounded solutions, that is, whether the critical value $\chi^*(n)$ defined below is finite.

**System.** Let $n\ge 2$, let $\Omega\subset\mathbb{R}^n$ be a bounded domain with smooth boundary and outer normal $\nu$, and let $\chi>0$. Admissible initial data are $u_0\in C^0(\overline{\Omega})$ with $u_0\ge 0$ and $u_0\not\equiv 0$, and $v_0\in W^{1,\infty}(\Omega)$ with $v_0>0$ in $\overline{\Omega}$. Consider

$$u_t=\Delta u-\chi\nabla\cdot\Bigl(\frac{u}{v}\nabla v\Bigr),\qquad v_t=\Delta v-v+u\qquad\text{in }\Omega\times(0,\infty),$$

with $\partial_\nu u=\partial_\nu v=0$ on $\partial\Omega\times(0,\infty)$. Classical solutions keep $v>0$, so the quotient $u/v$ is defined.

**Critical value.** Say that $\chi$ is *bounded-admissible in dimension $n$* if for every smooth bounded $\Omega\subset\mathbb{R}^n$ and all admissible data the problem has a global classical solution with $\sup_{t>0}\|u(\cdot,t)\|_{L^\infty(\Omega)}<\infty$. Set

$$\chi^*(n)=\sup\{\chi>0:\ \text{every }\chi'\in(0,\chi]\text{ is bounded-admissible in dimension }n\}\in(0,\infty].$$

**Question.** Is $\chi^*(n)<\infty$ for $n=2$, and for $n\ge 3$? If it is finite, what is its value?

## What would settle it

For a given $n$: a proof that every $\chi>0$ is bounded-admissible, which gives $\chi^*(n)=\infty$; or a domain, a value $\chi$ and admissible data whose classical solution is unbounded (blowing up in finite or infinite time), which gives $\chi^*(n)\le\chi$, together with the exact threshold.

## Status

Status (as of 2026-12-12): Open problem as posed by Lankeit and Winkler (2017, Section 1 of arXiv:1701.07391v1). This page records the cited open problem and asserts no theorem or independent status certification beyond the cited sources.

Lankeit and Winkler write that it "seems yet unclear to which extent the particular mechanism of taxis inhibition at large signal densities" in this system "is sufficient to prevent phenomena of blow-up". They record that global bounded classical solutions exist for all admissible data when $\chi<\chi_0(n)$, with some $\chi_0(2)>1.015$ and $\chi_0(n)=\sqrt{2/n}$ for $n\ge 3$; the results of Winkler, Fujie and Lankeit cited below are among those this bound collects. Their own Theorem 1.1 constructs global generalized solutions for every $\chi>0$ when $n=2$, for $\chi<\sqrt8$ when $n=3$ and for $\chi<n/(n-2)$ when $n\ge 4$; these generalized solutions are not shown to be classical or bounded.

## Depends on

None.

## Proof depends on

None.

## Expansion

A formal statement defines the Neumann problem above, admissible data, classical solutions with a maximal existence time, boundedness, the predicate `BoundedAdmissible n χ`, and $\chi^*(n)$ as the supremum of $\chi$ such that every $\chi'\le\chi$ is bounded-admissible. The yes/no core is the proposition `χstar 2 < ⊤`, with the analogous propositions for each $n\ge 3$; computing $\chi^*(n)$ exactly is a further statement once finiteness is known.

## Sources

- J. Lankeit and M. Winkler, *A generalized solution concept for the Keller–Segel system with logarithmic sensitivity: global solvability for large nonradial data*, Nonlinear Differential Equations and Applications 24 (2017), article 49; Section 1 and Theorem 1.1 in arXiv:1701.07391v1. <https://doi.org/10.1007/s00030-017-0472-8>
- M. Winkler, *Global solutions in a fully parabolic chemotaxis system with singular sensitivity*, Mathematical Methods in the Applied Sciences 34 (2011), 176–190. <https://doi.org/10.1002/mma.1346>
- K. Fujie, *Boundedness in a fully parabolic chemotaxis system with singular sensitivity*, Journal of Mathematical Analysis and Applications 424 (2015), 675–684. <https://doi.org/10.1016/j.jmaa.2014.11.045>
- J. Lankeit, *A new approach toward boundedness in a two-dimensional parabolic chemotaxis system with singular sensitivity*, Mathematical Methods in the Applied Sciences 39 (2016), 394–404. <https://doi.org/10.1002/mma.3489>

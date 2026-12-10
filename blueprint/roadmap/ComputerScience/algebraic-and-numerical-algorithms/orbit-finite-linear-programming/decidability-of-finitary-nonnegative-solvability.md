# Decidability of finitary nonnegative solvability

This page concerns orbit-finite systems of linear equations with integer coefficients. It asks whether an algorithm can decide if such a system has a finitary nonnegative solution, with real values or with integer values.

Fix a countably infinite set $\mathbb{A}$ of atoms with no structure but equality. A finite $T \subseteq \mathbb{A}$ *supports* a set $X$ if every permutation of $\mathbb{A}$ fixing $T$ pointwise maps $X$ to itself; $X$ is *finitely supported* if some finite $T$ supports it. The orbits under the permutations fixing $T$ pointwise are the *$T$-orbits*, and a finitely supported set is *orbit-finite* if it is a finite union of $T$-orbits for some finite support $T$.

For an orbit-finite set $C$, a *vector* over $C$ is a finitely supported function $\vec{x} : C \to \mathbb{R}$; it is an *integer* vector if its values are integers, *finitary* if $\vec{x}(c) \ne 0$ for only finitely many $c$, and *nonnegative* if $\vec{x}(c) \ge 0$ for every $c \in C$. For orbit-finite sets $B$ and $C$, an *orbit-finite system of linear equations* is a pair $(\vec{A}, \vec{t})$ of a finitely supported integer matrix $\vec{A} : B \times C \to \mathbb{Z}$ and a finitely supported integer target $\vec{t} : B \to \mathbb{Z}$, given finitely by a finite common support $T$ of $\vec{A}$ and $\vec{t}$, a list of the $T$-orbits making up $B$, $C$ and $B \times C$, and the integer values, in binary, of $\vec{t}$ and $\vec{A}$ on these orbits. A vector $\vec{x}$ over $C$ is a solution if for every $b \in B$ the inner product $\langle \vec{A}(b, \cdot), \vec{x} \rangle = \sum_{c \in C} \vec{A}(b, c)\vec{x}(c)$ has only finitely many non-zero terms and equals $\vec{t}(b)$; every solution is an $\mathbb{R}$-solution, and an integer one is a $\mathbb{Z}$-solution. For $\mathbb{F} \in \{\mathbb{R}, \mathbb{Z}\}$, *finitary nonnegative solvability of equations* over $\mathbb{F}$ asks whether a given orbit-finite system of linear equations has a finitary nonnegative $\mathbb{F}$-solution.

**Theorem.** Finitary nonnegative solvability of equations is decidable for both $\mathbb{R}$ and $\mathbb{Z}$.

## Depends on

- [Orbit-finite set](../../programming-language-semantics/nominal-sets/orbit-finite.md)
- [Orbit-finite linear inequality system](orbit-finite-linear-inequality-system.md)

## Proof depends on

None.

## Sources

- Arka Ghosh, Piotr Hofman and Sławomir Lasota, "Orbit-finite Linear Programming", Journal of the ACM 72(1), 39 pages, 2025, <https://doi.org/10.1145/3703909>; Theorem 20 of arXiv:2302.00802v4, <https://arxiv.org/abs/2302.00802v4>.

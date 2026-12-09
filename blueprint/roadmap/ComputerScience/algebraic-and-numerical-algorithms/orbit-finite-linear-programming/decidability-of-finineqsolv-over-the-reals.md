# Decidability of FinIneqSolv over the reals

This page asks whether an algorithm can decide if an orbit-finite system of linear inequalities with integer coefficients has a finitary real solution, that is, whether the problem $\mathrm{FinIneqSolv}(\mathbb{R})$ is decidable.

Fix a countably infinite set $\mathbb{A}$ of atoms with no structure but equality. A finite $T \subseteq \mathbb{A}$ *supports* a set $X$ if every permutation of $\mathbb{A}$ fixing $T$ pointwise maps $X$ to itself; $X$ is *finitely supported* if some finite $T$ supports it. The orbits under the permutations fixing $T$ pointwise are the *$T$-orbits*, and a finitely supported set is *orbit-finite* if it is a finite union of $T$-orbits for some finite support $T$.

For an orbit-finite set $C$, a *vector* over $C$ is a finitely supported function $\vec{x} : C \to \mathbb{R}$; it is *finitary* if $\vec{x}(c) \ne 0$ for only finitely many $c$, and *nonnegative* if $\vec{x}(c) \ge 0$ for every $c \in C$. For orbit-finite sets $B$ and $C$, an *orbit-finite system of linear inequalities* is a pair $(\vec{A}, \vec{t})$ of a finitely supported integer matrix $\vec{A} : B \times C \to \mathbb{Z}$ and a finitely supported integer target $\vec{t} : B \to \mathbb{Z}$. A vector $\vec{x}$ over $C$ is a *solution* if for every $b \in B$ the inner product $\langle \vec{A}(b, \cdot), \vec{x} \rangle = \sum_{c \in C} \vec{A}(b, c)\vec{x}(c)$ has only finitely many non-zero terms and $\langle \vec{A}(b, \cdot), \vec{x} \rangle \ge \vec{t}(b)$; an $\mathbb{R}$-solution is a solution. A system is given finitely by a finite common support $T$ of $\vec{A}$ and $\vec{t}$, a list of the $T$-orbits making up $B$, $C$ and $B \times C$, and the integer values, in binary, of $\vec{t}$ and $\vec{A}$ on these orbits.

The decision problem $\mathrm{FinIneqSolv}(\mathbb{R})$ asks whether a given orbit-finite system, given finitely as above, has a finitary $\mathbb{R}$-solution. Finitary nonnegative solvability of equations over $\mathbb{R}$ asks whether a given orbit-finite system of linear equations $(\vec{A}, \vec{t})$, given in the same way, has a finitary nonnegative real vector $\vec{x}$ with $\langle \vec{A}(b, \cdot), \vec{x} \rangle = \vec{t}(b)$ for every $b \in B$.

**Theorem.** $\mathrm{FinIneqSolv}(\mathbb{R})$ is decidable: an algorithm decides, for every orbit-finite system of linear inequalities given finitely as above, whether it has a finitary $\mathbb{R}$-solution. This is the part about $\mathrm{FinIneqSolv}(\mathbb{R})$ of the statement that for $\mathbb{F} = \mathbb{R}$ both problems are decidable; its other part, about finitary nonnegative solvability of equations over $\mathbb{R}$, is the page [Decidability of finitary nonnegative solvability](decidability-of-finitary-nonnegative-solvability.md).

## Depends on

- [Orbit-finite set](../../programming-language-semantics/nominal-sets/orbit-finite.md)
- [Orbit-finite linear inequality system](orbit-finite-linear-inequality-system.md)

## Proof depends on

None.

## Expansion

The real problem is decidable in exponential time, and in polynomial time for fixed atom dimension, where the atom dimension of an orbit is the size of the support of its elements.

## Sources

- Arka Ghosh, Piotr Hofman and Sławomir Lasota, "Orbit-finite Linear Programming", Journal of the ACM 72(1), 39 pages, 2025, <https://doi.org/10.1145/3703909>; Theorem 18 of arXiv:2302.00802v4, <https://arxiv.org/abs/2302.00802v4>.

# Undecidability of FinIneqSolv over the integers

This page asks whether an algorithm can decide if an orbit-finite system of linear inequalities with integer coefficients has a finitary integer solution, that is, whether the problem $\mathrm{FinIneqSolv}(\mathbb{Z})$ is decidable.

Fix a countably infinite set $\mathbb{A}$ of atoms with no structure but equality. A finite $T \subseteq \mathbb{A}$ *supports* a set $X$ if every permutation of $\mathbb{A}$ fixing $T$ pointwise maps $X$ to itself; $X$ is *finitely supported* if some finite $T$ supports it. The orbits under the permutations fixing $T$ pointwise are the *$T$-orbits*, and a finitely supported set is *orbit-finite* if it is a finite union of $T$-orbits for some finite support $T$.

For an orbit-finite set $C$, a *vector* over $C$ is a finitely supported function $\vec{x} : C \to \mathbb{R}$; it is an *integer* vector if its values are integers, and *finitary* if $\vec{x}(c) \ne 0$ for only finitely many $c$. For orbit-finite sets $B$ and $C$, an *orbit-finite system of linear inequalities* is a pair $(\vec{A}, \vec{t})$ of a finitely supported integer matrix $\vec{A} : B \times C \to \mathbb{Z}$ and a finitely supported integer target $\vec{t} : B \to \mathbb{Z}$. A vector $\vec{x}$ over $C$ is a *solution* if for every $b \in B$ the inner product $\langle \vec{A}(b, \cdot), \vec{x} \rangle = \sum_{c \in C} \vec{A}(b, c)\vec{x}(c)$ has only finitely many non-zero terms and $\langle \vec{A}(b, \cdot), \vec{x} \rangle \ge \vec{t}(b)$; it is a $\mathbb{Z}$-solution if it is an integer vector. A system is given finitely by a finite common support $T$ of $\vec{A}$ and $\vec{t}$, a list of the $T$-orbits making up $B$, $C$ and $B \times C$, and the integer values, in binary, of $\vec{t}$ and $\vec{A}$ on these orbits. The decision problem $\mathrm{FinIneqSolv}(\mathbb{Z})$ asks whether a given orbit-finite system has a finitary $\mathbb{Z}$-solution.

**Theorem.** $\mathrm{FinIneqSolv}(\mathbb{Z})$ is undecidable.

## Depends on

- [Orbit-finite set](../../programming-language-semantics/nominal-sets/orbit-finite.md)
- [Orbit-finite linear inequality system](orbit-finite-linear-inequality-system.md)

## Proof depends on

None.

## Expansion

Restricting to integer solutions changes solvability: the integer problem is undecidable, while the real problem is decidable ([Decidability of FinIneqSolv over the reals](decidability-of-finineqsolv-over-the-reals.md)).

## Sources

- Arka Ghosh, Piotr Hofman and Sławomir Lasota, "Orbit-finite Linear Programming", Journal of the ACM 72(1), 39 pages, 2025, <https://doi.org/10.1145/3703909>; Theorem 19 of arXiv:2302.00802v4, <https://arxiv.org/abs/2302.00802v4>.

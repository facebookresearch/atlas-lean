# Nonnegative equations reduce to FinIneqSolv

This page relates two decision problems over $\mathbb{F} \in \{\mathbb{R}, \mathbb{Z}\}$: finding a finitary nonnegative solution of an orbit-finite system of linear equations, and finding a finitary solution of an orbit-finite system of linear inequalities, the problem $\mathrm{FinIneqSolv}(\mathbb{F})$.

Fix a countably infinite set $\mathbb{A}$ of atoms with no structure but equality. A finite $T \subseteq \mathbb{A}$ *supports* a set $X$ if every permutation of $\mathbb{A}$ fixing $T$ pointwise maps $X$ to itself; $X$ is *finitely supported* if some finite $T$ supports it. The orbits under the permutations fixing $T$ pointwise are the *$T$-orbits*, and a finitely supported set is *orbit-finite* if it is a finite union of $T$-orbits for some finite support $T$.

For an orbit-finite set $C$, a *vector* over $C$ is a finitely supported function $\vec{x} : C \to \mathbb{R}$; it is an *integer* vector if its values are integers, *finitary* if $\vec{x}(c) \ne 0$ for only finitely many $c$, and *nonnegative* if $\vec{x}(c) \ge 0$ for every $c \in C$. For orbit-finite sets $B$ and $C$, an *orbit-finite system of linear inequalities* is a pair $(\vec{A}, \vec{t})$ of a finitely supported integer matrix $\vec{A} : B \times C \to \mathbb{Z}$ and a finitely supported integer target $\vec{t} : B \to \mathbb{Z}$, given finitely by a finite common support $T$ of $\vec{A}$ and $\vec{t}$, a list of the $T$-orbits making up $B$, $C$ and $B \times C$, and the integer values, in binary, of $\vec{t}$ and $\vec{A}$ on these orbits. A vector $\vec{x}$ over $C$ is a *solution* if for every $b \in B$ the inner product $\langle \vec{A}(b, \cdot), \vec{x} \rangle = \sum_{c \in C} \vec{A}(b, c)\vec{x}(c)$ has only finitely many non-zero terms and $\langle \vec{A}(b, \cdot), \vec{x} \rangle \ge \vec{t}(b)$; every solution is an $\mathbb{R}$-solution, and an integer one is a $\mathbb{Z}$-solution. The decision problem $\mathrm{FinIneqSolv}(\mathbb{F})$ asks whether a given orbit-finite system has a finitary $\mathbb{F}$-solution.

An *orbit-finite system of linear equations* is a pair $(\vec{A}, \vec{t})$ as above, given in the same way, whose solutions are the vectors $\vec{x}$ over $C$ with $\langle \vec{A}(b, \cdot), \vec{x} \rangle$ defined and equal to $\vec{t}(b)$ for every $b \in B$. *Finitary nonnegative solvability of equations* over $\mathbb{F}$ asks whether such a system has a finitary nonnegative $\mathbb{F}$-solution. A problem *reduces* to another if an algorithm maps each instance of the first to an instance of the second with the same answer.

**Lemma.** For $\mathbb{F} \in \{\mathbb{R}, \mathbb{Z}\}$, finitary nonnegative solvability of equations over $\mathbb{F}$ reduces to $\mathrm{FinIneqSolv}(\mathbb{F})$.

## Depends on

- [Orbit-finite set](../../programming-language-semantics/nominal-sets/orbit-finite.md)
- [Orbit-finite linear inequality system](orbit-finite-linear-inequality-system.md)

## Proof depends on

None.

## Sources

- Arka Ghosh, Piotr Hofman and Sławomir Lasota, "Orbit-finite Linear Programming", Journal of the ACM 72(1), 39 pages, 2025, <https://doi.org/10.1145/3703909>; Section 3 (a linear equality encoded by two opposite inequalities) of arXiv:2302.00802v4, <https://arxiv.org/abs/2302.00802v4>.

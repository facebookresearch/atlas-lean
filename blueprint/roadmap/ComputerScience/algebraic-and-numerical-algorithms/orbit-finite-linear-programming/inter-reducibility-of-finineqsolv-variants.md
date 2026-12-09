# Inter-reducibility of FinIneqSolv variants

This page compares three decision problems about orbit-finite linear systems over $\mathbb{F} \in \{\mathbb{R}, \mathbb{Z}\}$: finitary solvability of inequalities, solvability of inequalities by arbitrary finitely supported vectors, and nonnegative solvability of equations. It asks how these problems relate under reductions.

Fix a countably infinite set $\mathbb{A}$ of atoms with no structure but equality. A finite $T \subseteq \mathbb{A}$ *supports* a set $X$ if every permutation of $\mathbb{A}$ fixing $T$ pointwise maps $X$ to itself; $X$ is *finitely supported* if some finite $T$ supports it. The orbits under the permutations fixing $T$ pointwise are the *$T$-orbits*, and a finitely supported set is *orbit-finite* if it is a finite union of $T$-orbits for some finite support $T$.

For an orbit-finite set $C$, a *vector* over $C$ is a finitely supported function $\vec{x} : C \to \mathbb{R}$; it is *finitary* if $\vec{x}(c) \ne 0$ for only finitely many $c$. For orbit-finite sets $B$ and $C$, an *orbit-finite system of linear inequalities* is a pair $(\vec{A}, \vec{t})$ of a finitely supported integer matrix $\vec{A} : B \times C \to \mathbb{Z}$ and a finitely supported integer target $\vec{t} : B \to \mathbb{Z}$. A vector $\vec{x}$ over $C$ is a *solution* if for every $b \in B$ the inner product $\langle \vec{A}(b, \cdot), \vec{x} \rangle = \sum_{c \in C} \vec{A}(b, c)\vec{x}(c)$ has only finitely many non-zero terms and $\langle \vec{A}(b, \cdot), \vec{x} \rangle \ge \vec{t}(b)$. An $\mathbb{R}$-solution is a solution, and a $\mathbb{Z}$-solution is a solution with integer values. A system is given finitely by a finite common support $T$ of $\vec{A}$ and $\vec{t}$, a list of the $T$-orbits making up $B$, $C$ and $B \times C$, and the integer values, in binary, of $\vec{t}$ and $\vec{A}$ on these orbits.

The decision problem $\mathrm{FinIneqSolv}(\mathbb{F})$, for $\mathbb{F} \in \{\mathbb{R}, \mathbb{Z}\}$, asks whether a given orbit-finite system has a finitary $\mathbb{F}$-solution; its variant asks whether the system has an arbitrary (finitely supported) $\mathbb{F}$-solution. An *orbit-finite system of linear equations* is a pair $(\vec{A}, \vec{t})$ as above, given in the same way; a vector $\vec{x}$ over $C$ solves it if for every $b \in B$ the inner product $\langle \vec{A}(b, \cdot), \vec{x} \rangle$ is defined and equals $\vec{t}(b)$, and $\vec{x}$ is *nonnegative* if $\vec{x}(c) \ge 0$ for every $c \in C$. *Nonnegative $\mathbb{F}$-solvability* asks whether a given orbit-finite system of equations has a nonnegative $\mathbb{F}$-solution. A problem *reduces* to another if an algorithm maps each instance of the first to an instance of the second with the same answer, and two problems are *inter-reducible* if each reduces to the other.

**Theorem.** Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{Z}\}$ and consider $\mathrm{FinIneqSolv}(\mathbb{F})$: for the same $\mathbb{F}$ it is inter-reducible with the variant that asks for an arbitrary (finitely supported) $\mathbb{F}$-solution and with nonnegative $\mathbb{F}$-solvability of orbit-finite systems of equations.

## Depends on

- [Orbit-finite set](../../programming-language-semantics/nominal-sets/orbit-finite.md)
- [Orbit-finite linear inequality system](orbit-finite-linear-inequality-system.md)

## Proof depends on

None.

## Sources

- Arka Ghosh, Piotr Hofman and Sławomir Lasota, "Orbit-finite Linear Programming", Journal of the ACM 72(1), 39 pages, 2025, <https://doi.org/10.1145/3703909>; Theorem 17 of arXiv:2302.00802v4, <https://arxiv.org/abs/2302.00802v4>.

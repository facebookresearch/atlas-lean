# Array data dependence, dependence polyhedra, and distance vectors

Two dynamic statement instances in an affine loop nest have a data dependence if they access the same array element and at least one access is a write; the set of all dependent instance pairs forms a dependence polyhedron summarized by distance and direction vectors.

In an [affine loop nest](affine-loop-nests-and-iteration-domains.md), let statement $S$ execute access $r_1$ with affine subscript map $f_1 : \mathcal{D}_S \to \mathbb{Z}^k$ and statement $T$ execute access $r_2$ with affine subscript map $f_2 : \mathcal{D}_T \to \mathbb{Z}^k$ on the same array $X$, where at least one of $r_1, r_2$ is a write (classified in Allen and Kennedy as *true/flow* if $r_1$ writes and $r_2$ reads, *anti* if $r_1$ reads and $r_2$ writes, and *output* if both write, extending Bernstein's non-interference conditions).

**Dependence polyhedron.** The *dependence polyhedron* $\mathcal{P}_{S,T}(r_1, r_2)$ is the set of integer pairs $(\vec{i}, \vec{j}) \in \mathcal{D}_S \times \mathcal{D}_T$ satisfying

$$
(S, \vec{i}) \prec_{\mathrm{seq}} (T, \vec{j}) \qquad \text{and} \qquad f_1(\vec{i}, \vec{p}) = f_2(\vec{j}, \vec{p}).
$$

Decomposing $\prec_{\mathrm{seq}}$ by the first differing outer-loop level $\ell \in \{1, \dots, d_{ST}\}$ (plus the loop-independent case $\vec{i}_{1..d_{ST}} = \vec{j}_{1..d_{ST}}$) represents $\mathcal{P}_{S,T}(r_1, r_2)$ as a finite disjoint union of convex integer polytopes.

**Distance and direction vectors.** When $S$ and $T$ share a common $d$-deep loop nest ($d \le d_{ST}$), the *dependence distance vector* of a dependent pair $(\vec{i}, \vec{j})$ is $\vec{d} = \vec{j}_{1..d} - \vec{i}_{1..d} \in \mathbb{Z}^d$, which is lexicographically nonnegative ($\vec{d} \succeq_{\mathrm{lex}} \vec{0}$, and strictly positive $\vec{d} \succ_{\mathrm{lex}} \vec{0}$ for every loop-carried dependence). The *direction vector* records at each level $\ell$ the symbol `<` when $i_\ell < j_\ell$ (i.e., $d_\ell > 0$), `=` when $i_\ell = j_\ell$ ($d_\ell = 0$), and `>` when $i_\ell > j_\ell$ ($d_\ell < 0$).

## Depends on

- [Affine loop nests and polyhedral iteration domains](affine-loop-nests-and-iteration-domains.md)

## Proof depends on

- [Affine loop nests and polyhedral iteration domains](affine-loop-nests-and-iteration-domains.md)

## Sources

- A. J. Bernstein, "Analysis of Programs for Parallel Processing", *IEEE Transactions on Electronic Computers* EC-15(5):757–763, 1966, [doi:10.1109/PGEC.1966.264565](https://doi.org/10.1109/PGEC.1966.264565), Section II.
- R. Allen and K. Kennedy, *Optimizing Compilers for Modern Architectures*, Morgan Kaufmann, 2001, Chapter 2, Sections 2.2–2.3.
- U. Banerjee, *Dependence Analysis for Supercomputing*, Kluwer Academic Publishers, 1988, [doi:10.1007/978-1-4684-6894-6](https://doi.org/10.1007/978-1-4684-6894-6), Chapter 3 (Dependence).

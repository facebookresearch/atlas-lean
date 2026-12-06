# Borel density theorem

Every lattice $\Gamma$ in a connected semisimple real algebraic Lie group $G$ with no nontrivial compact factors is Zariski dense in $G$; consequently, every $\Gamma$-invariant subspace in a rational representation of $G$ is $G$-invariant, and the centralizer of $\Gamma$ in $G$ equals the center $Z(G)$.

**Theorem (Borel Density Theorem, 1960; Furstenberg, 1976).** Let $G$ be a connected semisimple real algebraic Lie group (for example, $G = \mathbf{G}(\mathbb{R})^\circ$ for a connected semisimple algebraic $\mathbb{R}$-group $\mathbf{G}$) having **no nontrivial compact normal subgroups** (no compact factors), and let $\Gamma \le G$ be a lattice (uniform or nonuniform).

1. (**Zariski density.**) $\Gamma$ is Zariski dense in $G$: every polynomial function on $G$ vanishing on $\Gamma$ vanishes on all of $G$.
2. (**Algebraic hull of representations.**) For every finite-dimensional rational representation $\rho : G \to \mathrm{GL}(V)$, every $\rho(\Gamma)$-invariant subspace of $V$ is $\rho(G)$-invariant.
3. (**Centralizer rigidity.**) The centralizer $C_G(\Gamma)$ equals the center $Z(G)$, and the normalizer $N_G(\Gamma)$ is discrete (containing $\Gamma$ with finite index when $Z(G)$ is finite).

**Sharpness of no compact factors.** If $G$ is compact (e.g. $G = \mathrm{SO}(3)$), the trivial subgroup $\Gamma = \{1\}$ is a lattice yet is not Zariski dense in $G$.

**Proof outline (Furstenberg, 1976).** Let $H = \overline{\Gamma}^{\mathrm{Zar}} \le G$ be the Zariski closure of $\Gamma$. By Chevalley's theorem, there is a rational representation $\rho : G \to \mathrm{GL}(V)$ and a $1$-dimensional subspace $L \subseteq V$ whose stabilizer in $G$ is $H$, giving a $G$-equivariant embedding $G / H \hookrightarrow \mathbb{P}(V)$ sending $eH \mapsto [L]$. Because $G / \Gamma$ has finite $G$-invariant probability measure, pushing this measure forward along $G / \Gamma \to G / H \hookrightarrow \mathbb{P}(V)$ yields a $G$-invariant Borel probability measure $\nu$ on $\mathbb{P}(V)$ supported on the orbit $G \cdot [L]$. By Furstenberg's lemma on projective measures, the stabilizer in $\mathrm{PGL}(V)$ of a Borel probability measure on $\mathbb{P}(V)$ has compact image modulo the kernel fixing the support; since $G$ has no nontrivial compact factors, $G$ acts trivially on $\operatorname{supp}(\nu) \ni [L]$. Thus $G$ fixes $[L]$, meaning $G = H = \overline{\Gamma}^{\mathrm{Zar}}$.

## Depends on

- [Lattices in locally compact and Lie groups](lattices-in-locally-compact-and-lie-groups.md)
- [Subgroup](../../../group-basics/subgroup.md)
- [Center of a group](../../../group-basics/group-center.md)

## Proof depends on

- [Lattices in locally compact and Lie groups](lattices-in-locally-compact-and-lie-groups.md)

## Sources

- Armand Borel, *Density properties for certain subgroups of semi-simple groups without compact components*, Annals of Mathematics 72 (1960), 179–188, [DOI 10.2307/1970150](https://doi.org/10.2307/1970150).
- Harry Furstenberg, *A note on Borel's density theorem*, Proceedings of the American Mathematical Society 55 (1976), 209–212, [DOI 10.1090/S0002-9939-1976-0422497-X](https://doi.org/10.1090/S0002-9939-1976-0422497-X).
- Robert J. Zimmer, *Ergodic Theory and Semisimple Groups*, Monographs in Mathematics 81, Birkhäuser, 1984, [DOI 10.1007/978-1-4684-9488-4](https://doi.org/10.1007/978-1-4684-9488-4), Chapter 3, Theorem 3.2.5.
- Dave Witte Morris, *Introduction to Arithmetic Groups*, Deductive Press, 2015, ISBN 978-0-9865716-0-2, [publisher](https://deductivepress.ca/), Chapter 4, Section 4.5.

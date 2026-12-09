# Uniform positive lower bound on lattice covolume

For a connected semisimple Lie group with finite center and no compact factors and a fixed Haar measure, the covolumes of all its lattices are bounded below by a positive constant.

**Corollary (Kazhdan–Margulis).** Let $G$ be a connected semisimple Lie group with finite center and no nontrivial compact normal subgroups, with a fixed Haar measure $\mu$. Then there exists $c_G > 0$, depending only on $(G, \mu)$, such that every lattice $\Gamma \le G$ satisfies

$$
\mu(G / \Gamma) \ge c_G.
$$

**Proof outline.** Choosing a small symmetric neighborhood $W$ of $e$ with $W^2 \subseteq U$, if $g \Gamma g^{-1} \cap U = \{e\}$ then the projection $W \to G / (g \Gamma g^{-1})$ is injective, immediately yielding $\mu(G / \Gamma) = \mu(G / g\Gamma g^{-1}) \ge \mu(W) = c_G > 0$. Constructing $U$ combines the Zassenhaus lemma (a small enough neighborhood where commutators contract in the Lie algebra, forcing $\langle \Gamma \cap U \rangle$ to be nilpotent) with the existence of a semisimple element moving any unipotent subgroup away from $U$ via the adjoint action on $\mathfrak{g}$.

## Depends on

- [Lattices in locally compact and Lie groups](lattices-in-locally-compact-and-lie-groups.md)

## Proof depends on

- [Kazhdan–Margulis theorem](kazhdan-margulis-theorem.md)

## Sources

- D. A. Kazhdan and G. A. Margulis, *A proof of Selberg's hypothesis*, Mathematics of the USSR – Sbornik 4 (1968), 147–152, [DOI 10.1070/SM1968v004n01ABEH002782](https://doi.org/10.1070/SM1968v004n01ABEH002782).
- M. S. Raghunathan, *Discrete Subgroups of Lie Groups*, Ergebnisse der Mathematik und ihrer Grenzgebiete 68, Springer, 1972, [DOI 10.1007/978-3-642-86426-1](https://doi.org/10.1007/978-3-642-86426-1), Chapter XI, Corollary 11.9.

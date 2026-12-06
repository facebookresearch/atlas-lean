# Kazhdan–Margulis theorem and uniform lower covolume bound

Every connected semisimple Lie group $G$ with no compact factors admits an identity neighborhood $U \subseteq G$ such that every discrete subgroup $\Gamma \le G$ has a conjugate $g \Gamma g^{-1}$ meeting $U$ trivially ($g \Gamma g^{-1} \cap U = \{e\}$), implying a strictly positive uniform lower bound $\operatorname{vol}(G / \Gamma) \ge c_G > 0$ over all lattices in $G$.

**Theorem (Kazhdan–Margulis, 1968; Raghunathan, Theorem 11.8 and Corollary 11.9).** Let $G$ be a connected semisimple Lie group with finite center and no nontrivial compact normal subgroups, equipped with a fixed Haar measure $\mu$. Then:

1. (**Uniform Kazhdan–Margulis neighborhood.**) There exists a nonempty open neighborhood $U$ of the identity $e \in G$ such that for every discrete subgroup $\Gamma \le G$, there exists $g \in G$ satisfying

    $$
    g \Gamma g^{-1} \cap U = \{e\}.
    $$

2. (**Uniform lower bound on lattice covolume.**) There exists a constant $c_G > 0$ depending only on $(G, \mu)$ such that every lattice $\Gamma \le G$ satisfies

    $$
    \mu(G / \Gamma) \ge c_G > 0.
    $$

    (For $G = \mathrm{PSL}_2(\mathbb{R})$ this specializes to Siegel's sharp bound $\operatorname{Area}(\mathbb{H}^2 / \Gamma) \ge \pi/21$, attained by the $(2, 3, 7)$-triangle group.)

3. (**Nonuniform lattices contain unipotents.**) Every nonuniform lattice $\Gamma \le G$ contains a nontrivial unipotent element.

**Proof outline.** Choosing a small symmetric neighborhood $W$ of $e$ with $W^2 \subseteq U$, if $g \Gamma g^{-1} \cap U = \{e\}$ then the projection $W \to G / (g \Gamma g^{-1})$ is injective, immediately yielding $\mu(G / \Gamma) = \mu(G / g\Gamma g^{-1}) \ge \mu(W) = c_G > 0$. Constructing $U$ combines the Zassenhaus lemma (a small enough neighborhood where commutators contract in the Lie algebra, forcing $\langle \Gamma \cap U \rangle$ to be nilpotent) with the existence of a semisimple element moving any unipotent subgroup away from $U$ via the adjoint action on $\mathfrak{g}$.

## Depends on

- [Lattices in locally compact and Lie groups](lattices-in-locally-compact-and-lie-groups.md)
- [Small-displacement set of a group action](../small-displacement-subgroups-compactness-step-of/small-displacement.md)
- [Fuchsian group signature, Gauss–Bonnet area formula, and Siegel's minimal-area bound](../paradoxicality-and-fuchsian-kleinian/fuchsian-signature-gauss-bonnet-and-siegel-area-bound.md)

## Proof depends on

- [Lattices in locally compact and Lie groups](lattices-in-locally-compact-and-lie-groups.md)
- [Small-displacement set of a group action](../small-displacement-subgroups-compactness-step-of/small-displacement.md)

## Sources

- D. A. Kazhdan and G. A. Margulis, *A proof of Selberg's hypothesis*, Mathematics of the USSR – Sbornik 4 (1968), 147–152, [DOI 10.1070/SM1968v004n01ABEH002782](https://doi.org/10.1070/SM1968v004n01ABEH002782).
- M. S. Raghunathan, *Discrete Subgroups of Lie Groups*, Ergebnisse der Mathematik und ihrer Grenzgebiete 68, Springer, 1972, [DOI 10.1007/978-3-642-86426-1](https://doi.org/10.1007/978-3-642-86426-1), Chapter XI, Theorem 11.8 and Corollary 11.9.

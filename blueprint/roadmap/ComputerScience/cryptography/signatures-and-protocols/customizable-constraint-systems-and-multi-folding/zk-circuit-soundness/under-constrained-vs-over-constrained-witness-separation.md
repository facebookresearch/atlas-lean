# Determinism plus completeness implies functional circuit soundness

For a total functional specification $S = \{(x, g(x)) : x \in D\}$, a constraint system $\mathcal{C}$ restricted to inputs in $D$ is sound for $S$ whenever it is both complete for $S$ and output-deterministic on $D$, separating functional under-constraint from over-constraint bugs.

Let $R$ be a commutative ring, $D \subseteq R^{n_{\mathrm{in}}}$ an input domain, and $g : D \to R^{n_{\mathrm{out}}}$ a function with graph $S = \{(x, g(x)) : x \in D\}$. Let $\mathcal{C}$ be an arithmetic constraint system over $R$, and write $\mathrm{IO}_D(\mathcal{C}) = \mathrm{IO}(\mathcal{C}) \cap (D \times R^{n_{\mathrm{out}}})$.

**Theorem (Pailoor et al., 2023).**

1. **Sufficiency of completeness and output determinism:** If $\mathcal{C}$ is complete for $S$ ($S \subseteq \mathrm{IO}_D(\mathcal{C})$) and output-deterministic on $D$, then $\mathrm{IO}_D(\mathcal{C}) = S$; in particular, $\mathcal{C}$ is sound for $S$ on $D$.
2. **Strictness of strong determinism:** Strong witness determinism implies output determinism, but the converse fails whenever an auxiliary witness wire $w$ is unconstrained yet decoupled from the output $y$ (for instance, an unused dummy witness $w$ leaves $\mathrm{IO}(\mathcal{C}) = S$ while admitting $|R|$ distinct witnesses per input).
3. **Orthogonality of under-constrained and over-constrained defects:** For a non-functional or partial specification $S$, a circuit $\mathcal{C}$ can be simultaneously over-constrained ($S \setminus \mathrm{IO}(\mathcal{C}) \neq \emptyset$, rejecting honest provers) and under-constrained ($\mathrm{IO}(\mathcal{C}) \setminus S \neq \emptyset$, accepting forged outputs).

## Proof sketch

For (1), let $(x, y) \in \mathrm{IO}_D(\mathcal{C})$, so $x \in D$ and there exists $w_1$ with $(x, y, w_1) \in \mathcal{R}_{\mathcal{C}}$. By completeness for $S$, since $x \in D$ we have $(x, g(x)) \in S \subseteq \mathrm{IO}_D(\mathcal{C})$, so there exists $w_2$ with $(x, g(x), w_2) \in \mathcal{R}_{\mathcal{C}}$. Output determinism on $D$ then forces $y = g(x)$, hence $(x, y) \in S$. Thus $\mathrm{IO}_D(\mathcal{C}) \subseteq S$, and combining with completeness gives $\mathrm{IO}_D(\mathcal{C}) = S$. For (2), adjoining a fresh witness variable $w_0$ appearing in no polynomial of $\mathcal{F}$ preserves $\mathrm{IO}(\mathcal{C})$ and output determinism while breaking strong determinism whenever $|R| \ge 2$. For (3), taking $D = R$ ($|R| \ge 3$) and $S = \{(0, 0), (1, 1)\}$ with constraint $x = 0$ accepts $(0, y)$ for all $y \in R$ (under-constrained) while rejecting $(1, 1)$ (over-constrained).

## Depends on

- [Relational semantics of an arithmetic constraint system](arithmetic-constraint-system-semantics.md)
- [Completeness, soundness, and determinism of ZK arithmetic circuits](circuit-completeness-soundness-determinism.md)

## Proof depends on

- [Relational semantics of an arithmetic constraint system](arithmetic-constraint-system-semantics.md)
- [Completeness, soundness, and determinism of ZK arithmetic circuits](circuit-completeness-soundness-determinism.md)

## Sources

- S. Pailoor et al., "Automated Detection of Under-Constrained Circuits in Zero-Knowledge Proofs", *Proc. ACM Program. Lang.* 7 (PLDI), Article 168, 2023, Section 3, Theorem 3.4 ([DOI 10.1145/3591282](https://doi.org/10.1145/3591282)).

# Margulis arithmeticity theorem

Every irreducible lattice $\Gamma$ in a connected center-free semisimple real Lie group $G$ of real rank at least $2$ with no compact factors is arithmetic — commensurable in $G$ with the image of the integer points $\mathbf{H}(\mathbb{Z})$ of a semisimple algebraic $\mathbb{Q}$-group $\mathbf{H}$.

A lattice $\Gamma \le G$ is **arithmetic** if there exist a connected semisimple algebraic group $\mathbf{H}$ defined over $\mathbb{Q}$ and a surjective continuous homomorphism $\pi : \mathbf{H}(\mathbb{R})^\circ \twoheadrightarrow G$ with compact kernel such that $\Gamma$ is **commensurable** in $G$ with $\pi(\mathbf{H}(\mathbb{Z}) \cap \mathbf{H}(\mathbb{R})^\circ)$ (meaning their intersection has finite index in both subgroups).

**Theorem (Margulis Arithmeticity Theorem, 1975 — Margulis, Ch. IX, Theorem 1.11).** Let $G$ be a connected, center-free semisimple real Lie group with no compact factors and **real rank $\operatorname{rank}_{\mathbb{R}}(G) \ge 2$**. Then every irreducible lattice $\Gamma \le G$ is **arithmetic**.

**Contrast with real rank $1$.** In real rank $1$, non-arithmetic lattices exist in $\mathrm{SO}(n, 1)$ for every $n \ge 2$ (Gromov–Piatetski-Shapiro, 1988), whereas lattices in the quaternionic and octonionic rank-$1$ groups $\mathrm{Sp}(n, 1)$ ($n \ge 2$) and $F_{4(-20)}$ are all arithmetic by the harmonic-map superrigidity theorems of Corlette (1992) and Gromov–Schoen (1992).

## Expansion

Decompose the deduction of arithmeticity from superrigidity into:

1. **Trace-field finiteness (local rigidity / Weil)**: showing that the adjoint trace field $K = \mathbb{Q}(\operatorname{tr}\operatorname{Ad}(\Gamma))$ is a finite algebraic number field and $\operatorname{Ad}(\Gamma) \subseteq \mathbf{G}(K)$.
2. **Integrality at finite places via non-Archimedean superrigidity**: for every finite place $v$ of $K$, applying non-Archimedean superrigidity to $\Gamma \to \mathbf{G}(K_v)$ forces the image to be precompact, hence $\operatorname{tr} \operatorname{Ad}(\gamma) \in \mathcal{O}_K$ for all $\gamma \in \Gamma$ (bounded denominators, so $\Gamma$ is commensurable with $\mathbf{G}(\mathcal{O}_K)$).
3. **Compactness of Galois conjugates via Archimedean superrigidity**: for every non-identity Archimedean embedding $\sigma : K \hookrightarrow \mathbb{C}$, Archimedean superrigidity forces ${}^\sigma \mathbf{G}(\mathbb{R})$ to be compact (otherwise $\sigma$ would extend continuously to $G$, contradicting distinctness of $\sigma$), so restriction of scalars $\mathbf{H} = \operatorname{Res}_{K/\mathbb{Q}} \mathbf{G}$ has $\mathbf{H}(\mathbb{R}) \cong G \times (\text{compact})$ and $\Gamma$ commensurable with $\pi(\mathbf{H}(\mathbb{Z}))$.

## Depends on

- [Lattices in locally compact and Lie groups](lattices-in-locally-compact-and-lie-groups.md)
- [Margulis superrigidity theorem](margulis-superrigidity-theorem.md)
- [Borel density theorem](borel-density-theorem.md)

## Proof depends on

- [Margulis superrigidity theorem](margulis-superrigidity-theorem.md)
- [Borel density theorem](borel-density-theorem.md)

## Sources

- G. A. Margulis, *Discrete Subgroups of Semisimple Lie Groups*, Ergebnisse der Mathematik und ihrer Grenzgebiete (3) 17, Springer, 1991, [DOI 10.1007/978-3-642-51445-6](https://doi.org/10.1007/978-3-642-51445-6), Chapter IX, Theorem 1.11.
- Dave Witte Morris, *Introduction to Arithmetic Groups*, Deductive Press, 2015, ISBN 978-0-9865716-0-2, [publisher](https://deductivepress.ca/), Chapters 5 and 16.
- M. Gromov and I. Piatetski-Shapiro, *Non-arithmetic groups in Lobachevsky spaces*, Publications Mathématiques de l'IHÉS 66 (1988), 93–103, [DOI 10.1007/BF02698928](https://doi.org/10.1007/BF02698928).
- Kevin Corlette, *Archimedean superrigidity and hyperbolic geometry*, Annals of Mathematics 135 (1992), 165–182, [DOI 10.2307/2946567](https://doi.org/10.2307/2946567).
- Mikhail Gromov and Richard Schoen, *Harmonic maps into singular spaces and $p$-adic superrigidity for lattices in groups of rank one*, Publications Mathématiques de l'IHÉS 76 (1992), 165–246, [DOI 10.1007/BF02699433](https://doi.org/10.1007/BF02699433).

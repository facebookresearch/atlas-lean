# The trivial mod-p Frobenius kills the Euler class

For a prime p, the Frobenius φ:TC^-(HF_p^triv)→TP(HF_p^triv) induces φ_*(x)=0 on the degree−2 generator x. Here $\mathrm{TC}^-(Y)=Y^{h\mathbb T}$ and $\mathrm{TP}(Y)=Y^{t\mathbb T}$ for the underlying circle-action spectrum $Y$; circle Tate is the cofiber of the norm $\Sigma Y_{h\mathbb T}\to Y^{h\mathbb T}$.

## Proof sketch

The canonical map $Y^{t\mathbb T}\to(Y^{tC_p})^{h(\mathbb T/C_p)}$ identifies the target with the $p$-completion of circle Tate by Nikolaus–Scholze Lemma II.4.2. For $Y=HF_p$, circle Tate is already $p$-complete because it is an $HF_p$-module. In the resulting Frobenius square the right vertical map is restriction from residual homotopy fixed points to $HF_p^{tC_p}$. It is an isomorphism on $\pi_{-2}$: it sends the invertible degree $-2$ class to a generator, by multiplicativity. The left vertical map evaluates circle homotopy fixed points in $HF_p$, whose $\pi_{-2}$ is zero. Commutativity gives $\varphi_*(x)=0$.

## Depends on

- [Circle cohomology of the trivial mod-p cyclotomic spectrum](trivial-hfp-circle-cohomology.md)
- [The homotopy-fixed-point spectrum of a circle action](../circle-action-euler-cofibers/circle-action-homotopy-fixed-point-spectrum.md)
- [The homotopy-orbit spectrum of a circle action](../circle-action-euler-cofibers/circle-action-homotopy-orbit-spectrum.md)

## Proof depends on

- [p-completion of the circle Tate spectrum](../../completion-and-fixed-point-comparisons/circle-tate-p-completion-comparison.md)

## Sources

- Clausen–Mathew–Morrow, K-theory and topological cyclic homology of henselian pairs — [source](https://doi.org/10.1090/jams/961), Lemma 2.10.
- Thomas Nikolaus and Peter Scholze, *On topological cyclic homology*, Acta Math. 221 (2018), 203–409 — [published article](https://doi.org/10.4310/ACTA.2018.v221.n2.a1), Corollary I.4.3, p. 238; Lemma II.4.2 and its proof, p. 262.

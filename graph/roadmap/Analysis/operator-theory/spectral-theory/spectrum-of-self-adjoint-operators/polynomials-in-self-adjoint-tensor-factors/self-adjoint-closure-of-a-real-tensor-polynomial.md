# Self-adjoint closure of a real tensor polynomial

For self-adjoint factors $A_j$ and a real polynomial $P$, the operator $T_P$ on the common power domain $\mathcal D_N$ is essentially self-adjoint. That is, its graph closure is the graph of a self-adjoint operator $\overline{T_P}$. It is the closure, not a claim that the initial finite tensor span is the full domain of a closed operator.

## Depends on

- [Closable operator and its closure](../../../symmetric-and-closed-unbounded-operators/closable-operator-and-closure.md)
- [Essentially self-adjoint operator and core](../../../symmetric-and-closed-unbounded-operators/essentially-self-adjoint-operator-and-core.md)
- [Tensor polynomial on the common power domain](tensor-polynomial-on-the-common-power-domain.md)
- [Closedness of a partial linear map](../../partial-hilbert-operators/closed-partial-linear-map.md)

## Proof depends on

- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../../spectral-measures-and-integrals/separable-unbounded-spectral-multiplication.md): represent each factor by a real multiplication operator; take the product of the representations, retaining any spectral multiplicities.
- [Dense factor spans generate a dense completed tensor span](../../../../hilbert-spaces/hilbert-tensor-products/dense-span-completed-tmul.md): apply ordinary tensor span density on bounded spectral cutoffs, where the polynomial multiplier is bounded; mere ambient density without cutoffs does not prove graph-norm density.
- [Spectral integration against a projection-valued measure](../../spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)

## Expansion

Attach the product multiplication representation used in Theorem 4.17, p. 143. To justify its compact-support core step, truncate in the spectral variables, approximate by finite sums of pure tensors on a bounded spectral box (where the multiplier is bounded), then remove the truncation in graph norm. This spells out the approximation rather than quoting a separate graph-norm lemma from that proof.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=155), 2nd ed., AMS Graduate Studies in Mathematics 157, §2.2, graph closure, p. 72; §4.6, sentence after (4.52), Theorem 4.17 and the first paragraph of its proof, p. 143; product-space identification in §1.4, (1.42)–(1.43), p. 53.

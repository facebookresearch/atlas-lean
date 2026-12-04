# The projective diagram model and its homotopy colimit

For a cofibrantly generated model category $\mathcal M$ that permits the small object argument and a small ordinary category $\mathcal I$, the projective model structure on $\mathcal M^{\mathcal I}$ has objectwise weak equivalences and fibrations. The colimit functor is left Quillen and its total left derived functor is the homotopy colimit $\operatorname{hocolim}_{\mathcal I}:\mathrm{Ho}(\mathcal M^{\mathcal I})\to\mathrm{Ho}(\mathcal M)$. Evaluation at $i$ has left adjoint sending $A$ to the diagram $j\mapsto\coprod_{\mathcal I(i,j)}A$.

## Proof sketch

Use the free evaluation-left-adjoint diagrams to transfer the generating cofibrations and generating trivial cofibrations. Objectwise lifting identifies the fibrations and trivial fibrations. The constant-diagram right adjoint preserves them, giving the colimit Quillen adjunction; deriving it gives the stated homotopy-colimit functor.

## Expansion

Supply the exact ordinary cofibrantly generated model-category and transfer/small-object proof inputs from the cited route. This construction is for ordinary indexing categories and does not prove an enriched-index projective model structure or a comparison with an enriched bar.

## Depends on

- [Ordinary model-category datum](../../../../Topology/homotopical-algebra/model-and-enriched-tensor-foundations/ordinary-model-category.md)

## Sources

- E. Riehl, Categorical Homotopy Theory, New Mathematical Monographs24, CambridgeUniversityPress2014. — [checked published source](https://emilyriehl.github.io/files/cathtpy.pdf), Theorem 12.3.2, pp. 155–156, explicitly requiring a cofibrantly generated model category permitting the small object argument; Corollary 11.5.3, p. 145, derived colimit..

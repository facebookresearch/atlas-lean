# Marx’s tiling formula characterizes quadrant tilings in Alt²

Let $T$ be a finite Wang tile set and $\varphi_T$ Marx’s tiling formula. There is a map from $\mathbb N\times\mathbb N$ to $T$ matching east to west and north to south across every horizontal and vertical successor pair if and only if some $\mathbf{Alt}^2$-model satisfies $\varphi_T$ at every world.

## Depends on

- [Marx’s quadrant-tiling formula](marx-quadrant-tiling-formula.md)
- [Alt² product models](alt-squared-product-models.md)
- [Global satisfiability over bimodal product frames](global-satisfiability-over-product-frames.md)
- [Wang tiles and valid tilings](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)

## Expansion

Marx uses the grid with its two successor functions for the tiling-to-model direction. The converse needs the step that reads a quadrant tiling from a model satisfying the clauses; the proof in the source states the equivalence without spelling out this extraction. A good expansion records the grid construction and the extraction as proof prerequisites, using only product models and not assuming that the original model has the grid as an induced submodel.

## Sources

- M. Marx, "Complexity of products of modal logics", *Journal of Logic and Computation* 9(2):197–214, 1999, doi:10.1093/logcom/9.2.197; [author's copy](https://staff.fnwi.uva.nl/m.j.marx/pub/products.pdf), §2, p. 6 (quadrant tiling), and §2.1, pp. 9–10 (the first step of the proof of Theorem 2.4, after AX 0–4).

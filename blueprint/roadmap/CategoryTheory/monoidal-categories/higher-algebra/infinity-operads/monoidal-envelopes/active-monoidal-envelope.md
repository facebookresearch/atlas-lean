# The symmetric monoidal envelope of an infinity-operad

For an infinity-operad $O^\otimes\to N\mathrm{Fin}_*$, define its symmetric monoidal envelope

$$\operatorname{Env}(O)=O^\otimes\times_{N\mathrm{Fin}_*}N\mathrm{Fin},$$

where finite sets acquire a disjoint basepoint. Objects are finite tuples of objects of $O_{\langle1\rangle}$. A morphism over $f:I\to J$ retains an $O$-operation from $(X_i)_{i\in f^{-1}(j)}$ to $Y_j$ for each $j$, with the operadic coherence. Disjoint union of tuples is the tensor product; the empty tuple is its unit. No tensor product in $O_{\langle1\rangle}$ is assumed.

## Construction

Pull back the active operadic maps and use the Segal decomposition into operation spaces. Concatenation of finite tuples defines the monoidal structure and its coherence. The canonical operadic map from O into its envelope retains all the operations, not merely the object inclusion.

## Depends on

- [Infinity-operad in the finite-pointed-set presentation](../infinity-operad.md)

## Sources

- Thomas Nikolaus and Peter Scholze, On topological cyclic homology, Acta Mathematica221(2018),203–409; [published article](https://doi.org/10.4310/ACTA.2018.v221.n2.a1) and [checked PDF](https://www.intlpress.com/site/pub/files/_fulltext/journals/acta/2018/0221/0002/ACTA-2018-0221-0002-a001.pdf), RemarkIII.3.5 p300, the full infinity-operad statement; PropositionsIII.3.2 andLemmaIII.3.3 pp297–299 supply the construction/proof.

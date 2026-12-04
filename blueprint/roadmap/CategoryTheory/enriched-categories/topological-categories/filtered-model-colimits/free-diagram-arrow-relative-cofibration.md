# A free diagram cell along an injective postcomposition map

Let $\mathcal M$ be a model category and $A\to B$ a cofibration. For an arrow $a:j\to k$ in an index category, fix an object $i$ and assume postcomposition $U=\mathcal I(i,j)\hookrightarrow V=\mathcal I(i,k)$ is injective. With $F_iA(j)=\coprod_UA$ and $F_iA(k)=\coprod_VA$, the map

$$
F_iA(k)\coprod_{F_iA(j)}F_iB(j)\longrightarrow F_iB(k)
$$

is a cofibration. After choosing the complement $V\setminus U$, it is the identity on the $U$-indexed copies of $B$ coproduct with the $(V\setminus U)$-indexed copies of $A\to B$.

## Proof sketch

The injection identifies $V$ with the disjoint union of $U$ and its complement. Expand the four copowers with that decomposition. The pushout identifies the $U$-copies of $A$ with their images in the $U$-copies of $B$, leaving the complement copies of $A$ unchanged. The displayed comparison is therefore the coproduct of identities and copies of the original cofibration, which is a cofibration by lifting and coproduct closure.

## Depends on

- [Ordinary model-category datum](../../../../Topology/homotopical-algebra/model-and-enriched-tensor-foundations/ordinary-model-category.md)
- [Postcomposition injective index](postcomposition-injective-index.md)

## Sources

- E. Riehl, Categorical Homotopy Theory, New Mathematical Monographs 24, Cambridge University Press, 2014. — [checked published source](https://emilyriehl.github.io/files/cathtpy.pdf), Lemma 11.5.4 and Remark 11.5.5, pp. 145–146; Lemma 11.1.4, closure of lifting classes under coproducts and pushouts.
- M. Hovey, Model Categories, Mathematical Surveys and Monographs 63, AMS, 1999. — [checked published source](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/hovey-model-cats.pdf), Corollary 1.1.11 and relative-cell closure in Section 2.1.

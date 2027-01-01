# Transport of hom objects along endpoint paths

Let $C$ be a fibrant complete $(n+1)$-fold Segal space, $n\ge 1$, with object space $O=C_{0,\ldots,0}$. Regard the source and target diagram of $C_{1,\bullet}$ as taking values in the constant space $O\times O$ via the essential-constancy equivalence. A path $p$ from $(x,y)$ to $(x',y')$ in that space determines an equivalence of $n$-fold Segal spaces

$$
H_C(x,y)\simeq H_C(x',y').
$$

One endpoint can stay fixed. To change endpoints by equivalences, use the corresponding paths in $O$ from completeness of the one-fold space $C_{\bullet,0,\ldots,0}$, using its Reedy-fibrant presentation. The path is part of the transport data.

More precisely, write $A=C_{1,\bullet}$ and $q:A\to O\times O$ for the endpoint map in the homotopy theory of $n$-fold Segal spaces. Let $f,g$ be objects of $A$ over the two ends of $p$. The map

$$
H_A(f,g)\longrightarrow \operatorname{Path}_{O\times O}(qf,qg)
$$

induced by $q$ has homotopy fibre at $p$ equivalent to $H_{H_C(x,y)}(f,g')$, where $g'$ is $g$ transported back along $p$. The path space here is viewed as constant in the remaining $n-1$ directions.

## Depends on

- [The hom object as an endpoint fibre](endpoint-hom-fibre.md)
- [Completeness of lower-height hom objects](hom-completeness.md)
- [Segal and complete Segal-space presentations](../../../../../Topology/simplicial-homotopy-theory/development-route/complete-segal-presentations.md)

## Proof depends on

- [Diagram model structures and realization](../../../../../Topology/homotopical-algebra/model-category-development/diagram-models-realization.md)

## References

- Rune Haugseng, [*Iterated spans and classical topological field theories*](https://arxiv.org/pdf/1409.0837v5#page=37), *Mathematische Zeitschrift* 289 (2018), arXiv:1409.0837v5, Definition 4.10 (p. 19) and Lemma 7.24 (pp. 37–38). Here the lemma on transport and mapping fibres over a constant space is specialized to the endpoint map used in the definition; this is also the map in the proof of Theorem 7.18 (p. 39).
- Charles Rezk, [*A model for the homotopy theory of homotopy theory*](https://arxiv.org/pdf/math/9811037v3#page=14), *Transactions of the American Mathematical Society* 353 (2001), arXiv:math/9811037v3, Proposition 6.4(4) (pp. 14–15) for the natural weak equivalence between the space of equivalences and the space of paths in the object space.

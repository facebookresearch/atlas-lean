# The free rigid symmetric monoidal infinity-category

Fix universes $U\in V$. For a $U$-small $\infty$-category $D$, the free rigid
symmetric monoidal $\infty$-category $\mathrm{Fr}^{\mathrm{rig}}(D)$ is characterized
by the equivalence of mapping spaces

$$
\operatorname{Map}^{\otimes}(\mathrm{Fr}^{\mathrm{rig}}(D),C)
\simeq \operatorname{Map}(D,C^{\mathrm{rig}}),
$$

natural in $D$ and the $U$-small symmetric monoidal $\infty$-category $C$, in
the enclosing universe $V$. Here $C^{\mathrm{rig}}$ is the full category on the
dualizable objects, not the maximal groupoid, and $C$ need not be rigid.

## Proof sketch

In the special $\Gamma$-diagram model, evaluation at the pointed singleton
$\langle1\rangle$ is right Quillen. Its left adjoint sends $D$ to the diagram
$h_{\langle1\rangle}\times D$, where $h_{\langle1\rangle}$ is the covariant
representable. Special fibrant replacement computes the derived free symmetric
monoidal object. Evaluation at $\langle1\rangle$ gives the adjunction on mapping
spaces. Apply the left adjoint to $C\mapsto C^{\mathrm{rig}}$ in symmetric monoidal
categories. The two adjunctions give the displayed equivalence, and rigidity
of the second adjoint's output makes this a free rigid category. The existence
argument for the second adjoint uses both small limits and filtered-colimit
preservation in the size-controlled presentable categories.

## Depends on

- [Dualizable object in a symmetric monoidal higher category](../../../monoidal-categories/higher-algebra/derived-morita-theory/stable-linear-categories/dualizable-object.md)
- [Symmetric monoidal infinity-category](../../../monoidal-categories/higher-algebra/derived-morita-theory/monoidal-categories-and-algebras/symmetric-monoidal-infinity-category.md)

## Proof depends on

- [Accessible dualizable-object functors and free rigid adjoints](coherent-actions-and-source-models/free-rigid-accessible-adjoint-application.md)

## Expansion

Give the free symmetric monoidal adjunction, the rigidification adjunction,
and their composite unit at $\langle1\rangle$. The mapping property
is one of derived mapping spaces natural in both variables.

## Sources

- Bertrand Toën and Gabriele Vezzosi, *Caractères de Chern, traces équivariantes et géométrie algébrique dérivée*, Selecta Mathematica 21 (2015), 449–554, [DOI](https://doi.org/10.1007/s00029-014-0158-6), [author edition](https://arxiv.org/pdf/0903.3292v2), §2.2 immediately after Definition 2.4, Theorem 2.10, Lemma 2.11, and Proposition 2.17 proof.
- Marc Hoyois, Sarah Scherotzke and Nicolò Sibilla, *Higher traces, noncommutative motives, and the categorified Chern character*, Advances in Mathematics (2017), [DOI](https://doi.org/10.1016/j.aim.2017.01.008), [author edition](https://arxiv.org/pdf/1511.03589v3), §2.2, pp. 9–10.

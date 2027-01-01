# Symmetric monoidal targets for strong, lax and oplax transformations

Let $C$ be a symmetric monoidal complete $n$-fold Segal space, $n\ge1$, with $C_m$ its value on the pointed set with $m$ nonbasepoint labels. Fix a transformation index $\mathbf k\in\mathbb N^n$. Each of the following assignments, with pointed maps acting through $C$, is again a symmetric monoidal complete $n$-fold Segal space:

$$
\begin{aligned}
(T^{\mathrm{lax}}_{\mathbf k} C)_{m,\mathbf j}
  &=\operatorname{Map}^h(\Theta^{\mathbf j;\mathbf k},C_m),\\
(T^{\mathrm{oplax}}_{\mathbf k} C)_{m,\mathbf j}
  &=\operatorname{Map}^h(\Theta^{\mathbf k;\mathbf j},C_m),\\
(T^{\mathrm{strong}}_{\mathbf k} C)_m
  &=[\Theta^{\mathbf k},C_m].
\end{aligned}
$$

Here $m\ge0$, and $\mathbf j\in\mathbb N^n$ indexes the cells of the target. The first two lines use the derived spaces of diagrams of the indicated rectangular shapes. In the last line the brackets denote the higher functor object, characterized for every complete $n$-fold Segal space $Z$ by the natural equivalence

$$
\operatorname{Map}^h(Z,[\Theta^{\mathbf k},C_m])\simeq
\operatorname{Map}^h(Z\times^h\Theta^{\mathbf k},C_m).
$$

The walking shape $\Theta^{\mathbf k}$ encodes a grid of composable cells with lengths $k_i$. In $\Theta^{\mathbf j;\mathbf k}$ the first block is horizontal, the second vertical. Glue the walking rectangles of Johnson-Freyd and Scheimbauer, Proposition 3.5, along matching target and source faces. For positive horizontal and vertical dimensions $p,q$, the top generator has dimension $p+q$. Its source uses the horizontal source face and its target the horizontal target face. After whiskering, the other face on the source side is the vertical target for odd $p$ and the vertical source for even $p$; the target side uses the opposite vertical face. In each block a zero entry cuts off the rest of that block. An all-zero block leaves the other grid alone.

Use the nerves of these shapes. For the rectangular shapes, view $C_m$ in the required higher dimensions by constant extension in the last directions. Resolve the source projectively or the target injectively when forming the derived mapping spaces. The face and degeneracy maps come from the maps of walking shapes. The square is a complete $n$-fold Segal object in complete $n$-fold Segal spaces, with the two blocks retaining their separate composition and interchange data.

For each variant $a$, the specialness comparison at $m$ is induced by all single-label projections:

$$
(T^a_{\mathbf k}C)_m\longrightarrow ((T^a_{\mathbf k}C)_1)^m.
$$

It is a weak equivalence at every $\mathbf j$, including the empty-product comparison at $m=0$. In particular the vertical endpoint maps for lax arrows and the horizontal endpoint maps for oplax arrows are maps of the symmetric monoidal diagrams.

## Depends on

- [All-arity operations of a special Γ diagram](gamma-operation-spans.md)
- [Truncation and extension of symmetric monoidal Segal spaces](gamma-truncation-extension.md)
- [Higher functor objects, evaluation and maximal cores](functor-objects-cores.md)
- [Strict omega-categories and strict n-categories](../strict-higher-categories-and-groupoids/strict-omega-categories.md)
- [Complete multi-fold Segal model structures](../../../../Topology/simplicial-homotopy-theory/development-route/multi-fold-segal-models.md)

## References

- Theo Johnson-Freyd and Claudia Scheimbauer, [*(Op)lax natural transformations, twisted quantum field theories, and “even higher” Morita categories*](https://arxiv.org/abs/1502.06526v3), *Advances in Mathematics* 307 (2017), 147–223. Author manuscript, convention after Definition 2.7 (p. 11), §3, Definition 3.1, Remark 3.2 and Proposition 3.5 (pp. 14–17), §5 (pp. 24–26, grid constructions, Remarks 5.4–5.5, Definitions 5.7 and 5.10 and Theorem 5.11), Definition 5.14 and Remark 5.15 (p. 29), Proposition 6.5 and Remark 6.6 (p. 32).

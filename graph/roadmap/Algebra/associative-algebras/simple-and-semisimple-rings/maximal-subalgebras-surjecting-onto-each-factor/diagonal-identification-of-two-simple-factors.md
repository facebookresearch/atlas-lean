# A diagonal pair in a maximal subalgebra of a product of simple algebras

Let $K$ be a field and $B=\prod_{r=1}^{t} B_r$ a finite product, where $B_r=M_{n_r}(D_r)$, $n_r\ge1$, and $D_r$ is a finite-dimensional division $K$-algebra with the scalars in its center. The algebras are associative. Let $A$ be a maximal proper $K$-subalgebra of $B$: no $K$-subalgebra lies strictly between $A$ and $B$. Assume that for every $r$ the coordinate projection $A\longrightarrow B_r$ is surjective.

**Iovanov–Sistko, Theorem 3.10 ($K$-algebra case).** There exist distinct indices $i,j$ with $B_i\cong B_j$ as $K$-algebras. Identify these two factors with the same matrix algebra. There is a $K$-algebra automorphism $\Phi$ of $B$ for which

$$
\Phi(A)=\{(b_1,\ldots,b_t)\in B : b_i=b_j\}.
$$

The coordinates other than $i,j$ are unrestricted; on the identified pair this is the image of $b\mapsto(b,b)$, the two-factor diagonal of Definition 3.7. If every $B_r$ is **central over $K$**, meaning $Z(B_r)=K$ via its scalar map, one can take $\Phi(b)=ubu^{-1}$ for a unit $u\in B^\times$.

## Depends on

- [A simple Artinian ring is a full matrix ring](../simple-artinian.md) describes the matrix-ring factors; here the $K$-algebra structures are specified, so the isomorphism between the repeated factors must preserve scalars.
- [Simple module over a ring](../../../modules/simple-module.md) gives the condition used on restriction: the column module $D_r^{n_r}$ of $B_r$ is nonzero and has no nontrivial proper submodule under the matrix action.

## Proof depends on

- Surjectivity of $A\to B_r$ means an $A$-stable subspace of the simple column module is already $B_r$-stable, so restriction preserves its simplicity.
- The proof applies the [Artin–Wedderburn decomposition of a semisimple algebra](../artin-wedderburn.md) to the restricted action: the endomorphism rings are unchanged, and maximality forces exactly one pair of column modules to become isomorphic over $A$, with the other types distinct.
- Proposition 3.9 describes the identification of the two matrix factors by the graph of an isomorphism; for central factors the [Skolem–Noether theorem](../../skolem-noether.md) makes the resulting automorphism of the identified simple factor inner, and conjugation in that coordinate suffices.

## Expansion

Track the two coordinate maps on the repeated simple type and state explicitly where centrality is needed for the inner automorphism.

## Sources

- Miodrag C. Iovanov and Alexander H. Sistko, *Maximal subalgebras of finite-dimensional algebras*, Forum Mathematicum **31** (2019), no. 5, 1283–1304, DOI `10.1515/forum-2019-0033` (Zbl 1429.16021). Locators in [arXiv:1705.00762v2](https://arxiv.org/abs/1705.00762v2): conventions in §1 on p. 4; Definition 3.7 and Proposition 3.9 on p. 13; Theorem 3.10 on pp. 13–14 and proof through p. 15.

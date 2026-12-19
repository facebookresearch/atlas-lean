# Draisma-Kuttler gluing theorem for equivariant tree models

For equivariant tree models, which include the general Markov model, the ideal of the model on a tree with at least two edges is the sum, over internal vertices, of the ideals of the star models obtained by flattening the tree at each vertex, so tree ideals are determined by star ideals with enlarged leaf spaces.

Let $H$ be a finite group and $V=\mathbb C^k$ a representation of $H$ by permutation matrices of the standard basis $e_1,\dots,e_k$. Let $T$ be a tree with leaf set $L$ and at least two edges. Put at every internal vertex $v$ the fixed $H$-invariant tensor $\delta_v=\sum_ie_i^{\otimes\deg v}$ and on every edge $e$ an arbitrary $H$-equivariant linear map $A_e:V\to V$; contracting gives a leaf tensor in $V^{\otimes L}$, and the Zariski closure of all such tensors is the equivariant tree model $X_T$, with ideal $I_T$. For an internal vertex $v$ whose removal leaves components with leaf sets $L_1,\dots,L_d$, put $W_j=V^{\otimes L_j}$ and identify $V^{\otimes L}=W_1\otimes\cdots\otimes W_d$. The vertex-flattened star model $\widehat X_v\subseteq W_1\otimes\cdots\otimes W_d$ is the Zariski closure of the tensors $(B_1\otimes\cdots\otimes B_d)\,\delta_v$ over all $H$-equivariant linear maps $B_j:V\to W_j$.

**Theorem (Draisma–Kuttler, 2009).** Under the hypotheses above (Theorem 1.7 of the source, with internal vertices sufficing by Remark 1.8(1) because $T$ has more than one edge), over $\mathbb C$,

$$
I_T=\sum_{v\ \text{internal}}I\big(\widehat X_v\big)\ \subseteq\ \mathbb C\big[V^{\otimes L}\big].
$$

Each summand is the ideal of a star model whose leaf spaces are the combined spaces $W_j$; the source's Theorem 1.6 further reduces such star models to stars with smaller leaf spaces, recursively. For a single edge the internal-vertex sum is empty, while the model can still have a nonzero ideal (for $H$ of order two swapping the basis of $\mathbb C^2$ it consists of the matrices commuting with the swap), so in general the source sums over all vertices, including leaf flattenings. For the trivial group, $\delta_v$ is the copy tensor of the latent-state model and $X_T$ is the complexified general Markov model.

## Depends on

None.

## Proof depends on

- [Complete reducibility and classification of algebraic representations of GL(V)](../../../../RepresentationTheory/lie-and-topological-representations/schur-weyl-duality/classification-of-algebraic-representations.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Equivariant tree models with copy tensors at internal vertices and equivariant edge maps.
2. Vertex flattenings and the star models with combined leaf spaces W_j.
3. Theorem 1.7 (sum of vertex-flattened star ideals) and the recursive reduction of Theorem 1.6.

## Sources

- [J. Draisma and J. Kuttler, *On the ideals of equivariant tree models*, Mathematische Annalen (2009)](https://doi.org/10.1007/s00208-008-0320-6)

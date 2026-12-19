# Sign of the action on the tagged root sets

**Sign criterion (Anderson–Bertelli–O’Dorney, proof of Lemma 3.8(b)).** Let $n\ge 2$, let $I=\{1,\ldots,n\}$ index the pairs, and let $B=I\times\{0,1\}$ be the set of their members. Let $W=\mathbb F_2^n\rtimes S_n$, with $S_n$ permuting the coordinates of $\mathbb F_2^n$. On the tagged disjoint union $B\sqcup I$, an element $(v,\sigma)\in W$ acts on $B$ by permuting the pairs by $\sigma$ and flipping their members according to $v=(v_1,\ldots,v_n)$, and on $I$ by $\sigma$ alone. In the reciprocal-polynomial setting, $B$ represents the reciprocal roots and $I$ represents the roots of the associated polynomial, one per pair.

Write $\tau(v,\sigma)$ for the resulting permutation, and set $s(v)=\sum_{i=1}^n v_i$ in $\mathbb F_2$, represented by $0$ or $1$. Then

$$\operatorname{sgn}(\tau(v,\sigma))=(-1)^{s(v)}\operatorname{sgn}(\sigma).$$

In particular, the permutation on the union is even exactly when the flip parity equals the parity of $\sigma$.

## Depends on

- The [Imprimitive action of a wreath product](../../../../../GroupTheory/permutation-groups/finite-permutation-groups/wreath-products-primitive-actions/imprimitive-wreath-action.md) supplies the action on the members of the pairs in $B$.
- The [Sign of a permutation of a finite set](../../../../../GroupTheory/permutation-groups/symmetric-groups/sign-of-a-permutation/sign-of-a-permutation.md) gives the sign of $\sigma$ on the pair indices.

## Proof depends on

- [Sign of the action on reciprocal roots](sign-on-reciprocal-roots.md) gives the sign on the first summand.

## Sources

- Theresa C. Anderson, Adam Bertelli and Evan M. O’Dorney, *Galois groups of reciprocal polynomials and the van der Waerden–Bhargava theorem*, *Algebra Number Theory* **20** (2026), no. 3, 603–628. DOI: `10.2140/ant.2026.20.603`. [arXiv:2406.18970v2](https://arxiv.org/pdf/2406.18970v2), §2, indexing the roots of the associated polynomial by reciprocal pairs, p. 6; §3, the definition of $G_2$ in Theorem 3.4, p. 8, and its identification as the inverse image of the alternating group for the disjoint-union action in the proof of Lemma 3.8(b), p. 10.

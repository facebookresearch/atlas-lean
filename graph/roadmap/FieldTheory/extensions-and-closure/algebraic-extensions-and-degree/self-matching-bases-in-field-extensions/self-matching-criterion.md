# When a subspace of a field extension is matched to itself

Let $K\subseteq L$ be an extension of commutative fields, and let $B\subseteq L$ be a $K$-linear subspace of finite dimension $n$. There is no finiteness assumption on $L/K$.

Given ordered bases $(a_1,\ldots,a_n)$ and $(b_1,\ldots,b_n)$ of $B$, let $H_i$ be the $K$-span of the $b_j$ with $j\ne i$. In Definition 2.1 the first basis is *matched* to the second when, for each $1\le i\le n$,

$$
\{x\in B:a_i x\in B\}\ \subseteq\ H_i.
$$

Thus the condition tests every $x\in B$, not just the vector $b_i$. In Definition 2.4, $B$ is *matched to itself* if for every ordered basis $(a_i)$ of $B$ there exists an ordered basis $(b_i)$ of $B$ satisfying these inclusions. It is not required to be the same basis.

**Eliahou–Lecouvey, Theorem 2.8 (= Theorem 5.1), commutative-field case.** The subspace $B$ is matched to itself if and only if $1_L\notin B$. For $B=0$ both bases are empty and there are no inclusions to test.

## Depends on

- As in [Degree of a field extension](../degree-of-a-field-extension.md), multiplication by elements of $K$ makes $L$ a vector space over $K$; here $n$ measures $B$, not all of $L$.
- [Every vector space has a basis](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/existence-of-bases/exists-basis.md) supplies basis coordinates, and [Any two bases are indexed by sets of the same cardinality](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/mk-eq-mk-of-basis.md) gives the common length $n$; $H_i$ consists precisely of vectors whose $i$th coordinate in the second basis is zero.

## Proof depends on

- Lemma 2.3 gives necessity: if $1_L\in B$, then $a_i1_L=a_i\in B$ would put $1_L$ in every $H_i$, although the only vector whose coordinates all vanish is zero.
- For a fixed source basis, Proposition 3.1 uses the linear form of [Rado's theorem on independent transversals](../../../../Combinatorics/matroid-theory/rado-s-theorem-on-independent-transversals/rado-matroidal-marriage-2.md) on annihilators (Theorem 3.2, derived using a finite union of bases) to reduce the existence of a matched basis to $\dim_K V_J\le n-|J|$ for each index set $J$, where $V_J=\{x\in B:a_i x\in B\text{ for all }i\in J\}$.
- If $1_L\notin B$, then $K\cap B=0$; for $U_J=\operatorname{span}_K\{a_i:i\in J\}$, both $U_J,V_J$ and all products $uv$ with $u\in U_J$, $v\in V_J$ lie in $B$, so Corollary 4.2 yields $|J|+\dim_K V_J\le n$ as required in the proof of Theorem 5.1.

## Expansion

- Define, for an ordered basis $(a_1,\ldots,a_n)$ of $B$ and $J\subseteq\{1,\ldots,n\}$, the subspace $V_J=\{x\in B:a_ix\in B\text{ for all }i\in J\}$ (Eliahou and Lecouvey, 2010, proof of Theorem 5.1, p. 10).
- Define, for a $K$-subspace $C\subseteq B$, its orthogonal $C^\perp=\{\phi\in B^*:\phi(C)=0\}$ in the dual space $B^*$ of $K$-linear forms on $B$ (Eliahou and Lecouvey, 2010, §3.2, p. 7).
- Prove that $\dim_K C^\perp=n-\dim_K C$ for every $K$-subspace $C\subseteq B$ (stated without proof in Eliahou and Lecouvey, 2010, §3.2, p. 7).
- Prove that if $(a_i)$ is matched to $(b_i)$, then $\dim_K V_J\le n-|J|$ for every $J\subseteq\{1,\ldots,n\}$ (Eliahou and Lecouvey, 2010, proof of Proposition 3.1, p. 8).
- Prove that a family $E_1,\ldots,E_n$ of $K$-subspaces of a $K$-vector space admits linearly independent vectors $x_1,\ldots,x_n$ with $x_i\in E_i$ for every $i$ if and only if $\dim_K\sum_{i\in J}E_i\ge|J|$ for every $J\subseteq\{1,\ldots,n\}$ (used without proof in Eliahou and Lecouvey, 2010, Theorem 3.2, p. 6, citing R. Rado, "A theorem on independence relations", Quart. J. Math. Oxford Ser. 13 (1942), 83–89).
- Prove that if $\dim_K V_J\le n-|J|$ for every $J$, then $\dim_K\sum_{i\in J}V_{\{i\}}^\perp\ge|J|$ for every $J$ (Eliahou and Lecouvey, 2010, proof of Proposition 3.1, p. 8).
- Prove that if linearly independent forms $\phi_1,\ldots,\phi_n\in B^*$ satisfy $\phi_i\in V_{\{i\}}^\perp$ for every $i$, then the basis $(b_i)$ of $B$ with dual basis $(\phi_i)$ satisfies $V_{\{i\}}\subseteq\operatorname{span}_K\{b_j:j\ne i\}$ for every $i$ (Eliahou and Lecouvey, 2010, proof of Proposition 3.1, p. 8).
- Prove that if $U,V$ are finite-dimensional $K$-subspaces of $L$ such that $U$, $V$ and every product $uv$ with $u\in U$, $v\in V$ lie in a $K$-subspace $X$ with $K\cap X=\{0\}$, then $\dim_KX\ge\dim_KU+\dim_KV$ (Eliahou and Lecouvey, 2010, Corollary 4.2, p. 9).
- Prove that for every basis $(a_i)$ of $B$ and every $J\subseteq\{1,\ldots,n\}$, the span $B_J$ of $\{a_i:i\in J\}$ has dimension $|J|$ and every product $uv$ with $u\in B_J$ and $v\in V_J$ lies in $B$ (Eliahou and Lecouvey, 2010, proof of Theorem 5.1, p. 10).
- Prove that if $1_L\notin B$, then $|J|+\dim_KV_J\le n$ for every basis $(a_i)$ of $B$ and every $J\subseteq\{1,\ldots,n\}$ (Eliahou and Lecouvey, 2010, proof of Theorem 5.1, pp. 10–11).

## Related results

- [The minimum dimension of a product span in a field extension](https://github.com/facebookresearch/atlas-lean/blob/9492553046a4442a86e3da3721e01da705634a70/graph/roadmap/FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/minimal-dimensions-of-product-spans/minimum-product-span.md) minimizes a product-span dimension for two prescribed dimensions under a separability hypothesis, rather than matching two bases of one subspace.
- [A common stabilizing subfield for small product spans with a fixed factor](https://github.com/facebookresearch/atlas-lean/blob/8274e2e2c9c3278321aee3753c325ff62ca5db86/graph/roadmap/FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/stabilizing-subfields-of-small-product-spaces/common-stabilizing-subfield.md) studies the subfield that stabilizes products of unusually small dimension.

## Sources

- Shalom Eliahou and Cédric Lecouvey, *Matching subspaces in a field extension*, Journal of Algebra **324** (2010), no. 12, 3420–3430, DOI `10.1016/j.jalgebra.2010.09.026` (Zbl 1263.16025). Locators in [arXiv:1208.2792v1](https://arxiv.org/abs/1208.2792v1): Definitions 2.1 and 2.4 on pp. 3–5; Lemma 2.3 on p. 4 and Theorem 2.8 on p. 5; Proposition 3.1 and Theorem 3.2 on p. 6, with the dimension-criterion proof on pp. 7–8; Corollary 4.2 on p. 9; Theorem 5.1 and its proof on pp. 10–11.

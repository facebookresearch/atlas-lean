# Global pure tensor sections on a compact base

Let $B$ be a compact Hausdorff finite-dimensional real $C^r$ manifold, $r\in\mathbb N\cup\{\infty\}$, and let $E_1,\ldots,E_m$ be finite-dimensional $C^r$ vector bundles on $B$, all with the same scalar field $\mathbb K=\mathbb R$ or $\mathbb C$, with $m\ge1$. For complex fibres the base is still real: regularity refers to real coordinates. Use the **same-base** tensor bundle, whose fibre at $x$ is $E_{1,x}\otimes\cdots\otimes E_{m,x}$. Its module of $C^r$ sections over $C^r(B;\mathbb K)$ has a finite generating family of the form

$$
 x\longmapsto s_1(x)\otimes\cdots\otimes s_m(x),\qquad s_j\in\Gamma^r(E_j).
$$

The family can be chosen before specifying the section to be expanded. The assertion is generation by **sums** of pure sections, not that each tensor section is pure: on a trivial plane bundle the identity endomorphism has rank two, whereas a single covector tensored with a vector has rank at most one.

## Proof

Around each point choose a real coordinate ball $U_i$ on which all the bundles are trivial, and a smaller concentric ball whose closure lies in it. By compactness finitely many of the smaller balls cover $B$. On $U_i$ choose frames $e_{ij,a}$ of $E_j$. Their pure tensors give a frame of the tensor bundle: the coefficients of a tensor product of sections are products of the factor coefficients. In particular a tensor product of global $C^r$ sections is $C^r$. The local basis vectors themselves need not extend to a global frame.

In each coordinate ball pull back a nonnegative Euclidean bump that is positive on the smaller closed ball and compactly supported in the larger ball. Extend it by zero outside the chart to obtain $b_i$. This is $C^r$ even for finite $r$ (continuous for $r=0$): in a chart it is a smooth function composed with a $C^r$ coordinate map, and it vanishes near the chart boundary. Since the smaller balls cover, $h_i=b_i/\sum_\ell b_\ell$ is a $C^r$ partition of unity with $\operatorname{supp}h_i\subset U_i$. Put

$$
 \psi_i=h_i\big/\Big(\sum_\ell h_\ell^{m+1}\Big)^{1/(m+1)}.
$$

The denominator is everywhere positive, so each $\psi_i$ is $C^r$, with the same support as $h_i$, and $\sum_i\psi_i^{m+1}=1$. This construction does **not** take an $(m+1)$st root of a cutoff at its zeros. Extend each $\psi_i e_{ij,a}$ by zero; these are global $C^r$ sections since their supports lie inside the chart.

Write a given section on $U_i$ in the tensor frame with coefficients $c_{i,\alpha}$, for multi-indices $\alpha=(a_1,\ldots,a_m)$. Each $\psi_i c_{i,\alpha}$ also extends by zero. Globally the section equals

$$
 \sum_{i,\alpha}(\psi_i c_{i,\alpha})
       (\psi_i e_{i1,a_1})\otimes\cdots\otimes(\psi_i e_{im,a_m}).
$$

Indeed, for each $i$ the inner sum is exactly $\psi_i^{m+1}$ times the original section. There are finitely many charts and frame vectors, and the pure sections in the formula are independent of the chosen coefficients. This proves the assertion. In module language this gives surjectivity of the canonical tensor-of-sections map; the argument claims neither injectivity nor an analytic cutoff theorem.

## Proof depends on

- [Regularity in a local frame](cont-mdiff-on-iff-coeff.md): test regularity on the local coefficient functions. For complex fibres over a real base take real and imaginary parts in local complex frames.
- [Existence of smooth partitions of unity](../partition-of-unity-existence.md): the smooth compact-manifold case of the supported cutoffs in the proof. For a $C^r$ manifold the corresponding $C^r$ partition suffices.

## Sources

- Frédéric Paulin, [*Groupes et géométries*, M2 AAG 2026–27, §2.2.4, E.37(1–2), p.161](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_georiem.pdf#page=161), [Schème pp.227–228](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_georiem.pdf#page=227). The extra cutoff factor for the coefficient is essential to this proof.
- For the smooth tensor bundle and regularity of binary pure sections, compare [Tau Ceti, `VectorBundle/TensorProduct.lean`, at `0c703d5`](https://github.com/TauCetiProject/TauCeti/blob/0c703d54281890e99b303ac2f25914c965a19b0a/TauCeti/Geometry/Manifold/VectorBundle/TensorProduct.lean#L178-L231). Its construction and the [B2.1 associated-bundle programme](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/SmoothBundlesConnections/README.md#L829-L859) are not formal proofs of the global generation assertion above.

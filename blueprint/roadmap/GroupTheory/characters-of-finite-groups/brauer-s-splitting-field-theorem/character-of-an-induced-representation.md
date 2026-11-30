# Character of an induced representation

Let $k$ be a field, $G$ a finite group, $H \le G$ a subgroup, and $\rho$ a representation of $H$ on a finite-dimensional
$k$-vector space $W$, with character $\chi_W(h) = \operatorname{tr} \rho(h)$. The induced representation
$\operatorname{Ind}_H^G W = k[G] \otimes_{k[H]} W$ of $G$ is finite-dimensional, of dimension $[G : H] \dim W$, and its character is
$$\operatorname{tr}\big(\operatorname{Ind}_H^G \rho\,(g)\big) = \sum_{xH \in G/H,\ x^{-1} g x \in H} \chi_W(x^{-1} g x)$$
for every $g \in G$, the sum running over the left cosets $xH$ with $x^{-1} g x \in H$ (the summand does not depend on the
representative $x$). When $|H|$ is invertible in $k$, this is $|H|^{-1} \sum_{x \in G,\ x^{-1} g x \in H} \chi_W(x^{-1} g x)$, the
Frobenius formula.

Proof. The subspaces $x \otimes W$, for $x$ running over representatives of the left cosets of $H$, give a direct sum
decomposition of $\operatorname{Ind}_H^G W$, each isomorphic to $W$. An element $g$ permutes these blocks as it permutes the
cosets, so only the cosets with $g x H = x H$ contribute to the trace; on such a block, with $g x = x h$ and
$h = x^{-1} g x \in H$, it acts as $\rho(h)$ under the identification with $W$, which contributes $\chi_W(x^{-1} g x)$.

## Depends on

This node has no prerequisites.

## Proof depends on

This node has no prerequisites.

## Sources

- P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and E. Yudovina, *Introduction to
  representation theory*, [arXiv:0901.0827](https://arxiv.org/abs/0901.0827): §4.8, Definition 4.28 and Remark 4.30,
  p. 52, and §4.9, Theorem 4.32 (the Mackey formula) and its proof, p. 53. Etingof et al. define the induced representation as the
  $H$-equivariant functions $G \to W$, which is isomorphic to $k[G] \otimes_{k[H]} W$ for finite $G$, and state the formula with
  $x g x^{-1}$ for right cosets.

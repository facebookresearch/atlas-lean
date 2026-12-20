# Three normal forms for involutory reversal on the polynomial plane

Let $G=\operatorname{Aut}_{\mathrm{pol}}(\mathbb C^2)$, the group of pairs of complex coordinate polynomials with a polynomial inverse. Products mean composition, with the rightmost map applied first. Write $A$ for the affine subgroup, $E$ for the elementary subgroup of maps $(x,y)\mapsto(\alpha x+p(y),\beta y+\eta)$ with $\alpha\beta\ne0$, and $S=A\cap E$. A nontrivial cyclically reduced word has at least two factors alternating between $A\setminus S$ and $E\setminus S$, with its first and last factors in different subgroups.

Suppose $g\in G$ has a polynomial involution $R$ as a reversor: $R^2=1$ and $RgR=g^{-1}$. Assume the nontrivial case **(R2)** of (13): after conjugation $g$ has a cyclically reduced expression $U^{-1}\tilde r_1 U\tilde r_0$ with involutions $\tilde r_0,\tilde r_1$ in the affine or elementary factors. The intervening word $U$ may be empty; the whole expression must still be of type (R2). This excludes maps conjugate into $A$ or $E$.

Put $t(x,y)=(y,x)$. Write $H=h_m\cdots h_1$ for a product of generalized Hénon maps

$$
h_i(x,y)=(y,p_i(y)-\delta_i x),\qquad p_i\in\mathbb C[y],\quad \deg p_i\ge2,\quad\delta_i\in\mathbb C^\times,
$$

with the empty product understood as the identity. According to the types of the two involutions in the reduced expression, $g$ is conjugate in $G$ to a cyclically reduced representative of one of these forms:

| Involution types | Representative |
|---|---|
| Both affine (AA) | $H^{-1}tHt$ |
| One elementary and one affine (EA) | $H^{-1}e_{m+1}Ht$ |
| Both elementary (EE) | $tH^{-1}e_{m+1}Ht e_0$ |

Here $e_0$ and $e_{m+1}$, when present, are elementary involutions. The Hénon factors can be normalized: each $p_i$ is monic and its coefficient of $y^{\deg p_i-1}$ vanishes. The elementary involutions can be normalized at the same time. In Proposition 4’s convention their possible forms are

- $(-x+P(y),y)$ with $P$ monic and the coefficient immediately below its leading term zero;
- $(x+P(y),-y)$ with $P$ monic and odd;
- $(-x+P(y),-y)$ with $P$ monic and even.

With these normalizations the composition is determined up to finitely many choices, not necessarily a single representative.

## Depends on

- [Polynomial automorphisms of ℂ²](../../../../Dynamics/complex-dynamics/wandering-domains-in-higher-dimensional-complex/is-polynomial-automorphism.md), for the group $G$.
- [Regular functions](../../polynomial-maps-between-affine-spaces/regular-function.md) and [Composition of regular functions](../../polynomial-maps-between-affine-spaces/comp.md), for polynomial coordinates and the order of substitution.
- [Amalgamated free product (pushout of groups)](../../../../GroupTheory/free-groups/free-products/amalgamated-free-product.md), for the reduced-word convention in the plane automorphism group: Gómez–Meiss recall Jung’s description in §2 (pp. 3–4).
- Gómez–Meiss, (2), (4)–(8) and (13) (pp. 2–4, 8), for Hénon maps, the two subgroups and the nontrivial type (R2).

## Proof depends on

- Proposition 3 (p. 6) reduces a polynomial involution up to conjugacy to an involution in the affine or elementary subgroup.
- Proposition 4 (p. 6) normalizes elementary involutions by conjugation with maps in $S$ commuting with $t$.
- Proposition 5 (p. 7) identifies $t$ as an $S$-conjugacy representative for the nonelementary affine involutions.
- Lemma 6 (p. 8), using the Hénon normalization of Friedland–Milnor as recalled there, normalizes the intervening factors with diagonal affine changes at the two ends.
- The reduced-word conjugacy criterion of Theorem 2 (pp. 4–5) and the normalization constraints in §4 (pp. 11–13) control rescalings and cyclic reorderings.

## Expansion

Formalize Theorem 7 for type (R2), distinguishing the three endpoint types and the finite ambiguity of the normalized composition.

## Related results

- [Finite even order of a polynomial reversor](https://github.com/facebookresearch/atlas-lean/blob/d5aee59b8599ec068c3bc65dab6d8baa2839fd3b/graph/roadmap/Algebra/polynomials/polynomial-automorphisms-of-the-plane/orders-of-polynomial-reversors/finite-even-order.md): Gómez–Meiss’s later *Nonlinearity* paper treats possible reversor orders; here the reversor is assumed to be an involution and the conclusion describes the map it reverses.

## Sources

- A. Gómez and J. D. Meiss, [*Reversible polynomial automorphisms of the plane: the involutory case*](https://doi.org/10.1016/S0375-9601%2803%2900605-4), *Physics Letters A* **312** (2003), nos. 1–2, 49–58. Locators refer to [arXiv:nlin/0209055v1](https://arxiv.org/pdf/nlin/0209055v1): (2), §2 and Propositions 3–5, pp. 2–7; (13), Lemma 6 and Theorem 7, pp. 8–9; proof in §4, pp. 9–13.

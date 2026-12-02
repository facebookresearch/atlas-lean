# Frobenius reciprocity: a linear isomorphism between restriction and coinduction hom spaces

Let $k$ be a commutative ring and $\varphi\colon G \to H$ a homomorphism of monoids. For a representation $B$ of $H$ and a representation $A$ of $G$ over $k$, there is a $k$-linear isomorphism

$$
\operatorname{Hom}_G(\operatorname{Res} B, A) \cong \operatorname{Hom}_H(B, \operatorname{Coind} A)
$$

between the morphisms of $G$-representations from the restriction of $B$ along $\varphi$ to $A$ and the morphisms of $H$-representations from $B$ to the coinduced representation of $A$. It sends $f$ to $b \mapsto \big(h \mapsto f(h \cdot b)\big)$, and its inverse evaluates at $1$. For the inclusion of a subgroup $G$ of a group $H$, over a field, this is Frobenius reciprocity in the form of Etingof et al., with $\operatorname{Ind}$ in their function model.

**Remark (not part of the linked statement).** The isomorphism is natural in $A$ and $B$: restriction is left adjoint to coinduction.

## Sources

- At the Mathlib revision below, naturality and the adjunction are `Rep.resCoindAdjunction` in `Mathlib.RepresentationTheory.Coinduced`.
- P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and E. Yudovina, *Introduction to representation theory*, version of January 10, 2011, <https://math.mit.edu/~etingof/replect.pdf>, Theorem 4.33 (Frobenius reciprocity) and its proof, p. 56 (groups over a field; the commutative-ring and monoid setting follows the Mathlib declaration below).
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`Rep.resCoindHomEquiv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RepresentationTheory/Coinduced.lean#L279 "Rep.resCoindHomEquiv").

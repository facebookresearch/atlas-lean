# Encoding a binary predicate as a System F type

For each binary relation symbol $p$, choose marker variables $p_1,p_2,p_3$. All predicate markers are pairwise distinct, including across different predicates, and none is one of the five other distinguished variables $\spadesuit,\bullet,\circ_1,\circ_2,\star$. Write $b$ for $\bullet$ and $s$ for $\star$. For any types $A,B$, set $A^b=A\to b$ and define

$$
 p_{AB}=(A^b\to p_1)\to(B^b\to p_2)\to p_3,
 \qquad p(A,B)=p_{AB}\to s.
$$

The atom $p(\alpha_i,\alpha_j)$ is translated as $p(X_i,X_j)$, with a type variable $X_i$ for each individual variable $\alpha_i$, separate from the markers. Falsity translates to its own distinguished type variable (written $\spadesuit$), and the translation commutes with implication. These are the atomic and implicational clauses; the auxiliary types for quantification have a separate definition.

## Depends on

- [Restricted sequents of dyadic intuitionistic logic](dyadic-sequents.md)
- [Scoped types of pure System F](../../scoped-pure-system-f/ty.md)

## Proof depends on

None (definition).

## Sources

- P. Pistone and L. Tranchini, [“What’s Decidable About (Atomic) Polymorphism?”](https://doi.org/10.4230/LIPIcs.FSCD.2021.27), FSCD 2021, §3, pp. 27:6–7, the distinguished variables and the displayed translation before Proposition 1.

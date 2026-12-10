# Cobb–Douglas unit costs satisfy single crossing

Let industry $i$ have a [Cobb–Douglas technology with Hicks-neutral productivity](cobb-douglas-technology-with-hicks-neutral-productivity.md), and restrict its supplier sets to subsets of $N \setminus \{i\}$, so that it does not use its own good.

**Theorem.** On these supplier sets, industry $i$'s unit cost satisfies the [technology-price single-crossing condition](technology-price-single-crossing-condition.md). That is, for supplier sets $S_i \subseteq S'_i \subseteq N \setminus \{i\}$ and prices $P, P' \in \mathbb{R}^n_{>0}$ with $P'_j \le P_j$ for every $j \ne i$,

$$K_i\bigl(S'_i, A_i(S'_i), P\bigr) \le K_i\bigl(S_i, A_i(S_i), P\bigr) \implies K_i\bigl(S'_i, A_i(S'_i), P'\bigr) \le K_i\bigl(S_i, A_i(S_i), P'\bigr).$$

**Proof.** By the [unit cost of a Cobb–Douglas technology](unit-cost-of-a-cobb-douglas-technology.md), unit costs are positive, and for every price vector $Q \in \mathbb{R}^n_{>0}$,

$$\frac{K_i(S'_i, A_i(S'_i), Q)}{K_i(S_i, A_i(S_i), Q)} = \frac{A_i(S_i)}{A_i(S'_i)} \prod_{j \in S'_i \setminus S_i} Q_j^{\alpha_{ij}}.$$

Every $j \in S'_i \setminus S_i$ differs from $i$, so $0 < P'_j \le P_j$ and $P_j'^{\,\alpha_{ij}} \le P_j^{\alpha_{ij}}$, because $\alpha_{ij} > 0$. Hence the ratio at $P'$ is at most the ratio at $P$. If the ratio at $P$ is at most $1$, so is the ratio at $P'$, and that is the conclusion. ∎

The page assumes that industry $i$'s supplier sets exclude its own good. The source's Proposition 2 reads: "Suppose $F_i(S_i, A_i(S_i), L_i, X_i)$ is in the Hicks-neutral Cobb–Douglas family. Then the unit cost function $K_i(S_i, A_i(S_i), P)$ satisfies the technology-price single-crossing condition."

## Depends on

- [Cobb–Douglas technology with Hicks-neutral productivity](cobb-douglas-technology-with-hicks-neutral-productivity.md)
- [Technology-price single-crossing condition](technology-price-single-crossing-condition.md)

## Proof depends on

- [Unit cost of a Cobb–Douglas technology](unit-cost-of-a-cobb-douglas-technology.md)

## Sources

- D. Acemoglu and P. D. Azar, "Endogenous production networks", *Econometrica* 88(1):33–82, 2020, <https://doi.org/10.3982/ECTA15899>: Section 4.2, Proposition 2, p. 47, whose proof the source gives in its Supplemental Material; the argument here uses the unit cost (8).

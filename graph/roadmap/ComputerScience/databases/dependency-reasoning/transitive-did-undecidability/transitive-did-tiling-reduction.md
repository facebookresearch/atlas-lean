# The transitive-DID encoding is equivalent to origin-constrained quadrant tiling

A fixed origin-constrained quadrant tiling system can be encoded by disjunctive inclusion dependencies over one transitive relation so that tilings are exactly countermodels to a fixed union of conjunctive queries.

**Lemma.** Fix colors $C_1, \ldots, C_k$ and forbidden-pair sets $H$ and $V$. There are a fixed arity-two signature $\sigma = \sigma_B \sqcup \sigma_D$, a fixed set $\Sigma$ of [disjunctive inclusion dependencies](../disjunctive-inclusion-dependencies.md), and a fixed union of conjunctive queries $Q$ over $\sigma_B$ with the following property. The distinguished signature is $\sigma_D = \{S^+\}$, where $S^+$ is required to be transitive. Every finite color sequence $\vec c = c_0, \ldots, c_n$ determines a finite set of facts $F_0(\vec c)$, and $\vec c$ extends to an origin-constrained tiling if and only if there is a possibly infinite set of facts $F \supseteq F_0(\vec c)$ such that $F$ satisfies $\Sigma$, interprets $S^+$ transitively, and does not satisfy $Q$.

The base signature has a binary successor relation $S^0$, a binary relation $K_i$ for each color $C_i$, and a unary relation $K'_i$ for each color. The dependencies are

$$
S^0(x,y) \to \exists z\, S^0(y,z), \qquad
S^0(x,y) \to S^+(x,y),
$$

$$
S^+(x,y) \to \bigvee_i K_i(x,y), \qquad
S^+(x,y) \to \bigvee_i K_i(y,x), \qquad
S^+(x,y) \to \bigvee_i K'_i(x).
$$

For each $(C_i,C_j) \in V$, the UCQ has the three existentially closed disjuncts

$$
K_i(x,y) \wedge S^0(y,y') \wedge K_j(x,y'),
$$

$$
K'_i(y) \wedge S^0(y,y') \wedge K_j(y,y'),
$$

$$
K_i(y',y) \wedge S^0(y,y') \wedge K'_j(y').
$$

For each $(C_i,C_j) \in H$, it has the analogous three disjuncts

$$
K_i(x,y) \wedge S^0(x,x') \wedge K_j(x',y),
$$

$$
K'_i(x) \wedge S^0(x,x') \wedge K_j(x',x),
$$

$$
K_i(x,x') \wedge S^0(x,x') \wedge K'_j(x').
$$

The source labels the disjuncts through $S^0(y,y')$ by $H$ and those through $S^0(x,x')$ by $V$. Under its encoding $K_\ell(a_p,a_q)$ as $f(p,q)=C_\ell$, those labels apply $H$ to vertical neighbors and $V$ to horizontal neighbors. The display above interchanges the labels so that it encodes the tiling problem as defined. The UCQ and CQ undecidability conclusions are unchanged, because the fixed source problem can be chosen with the names $H$ and $V$ exchanged before performing the reduction.

For fresh $a_0, \ldots, a_n$, the initial facts contain $S^0(a_i,a_{i+1})$ for $0 \le i < n$, contain $K_j(a_0,a_i)$ when $0 < i \le n$ and $c_i = C_j$, and contain $K'_j(a_0)$ when $c_0 = C_j$. The relation $K'_i$ represents the diagonal case $K_i(x,x)$ without repeating a variable in an inclusion dependency.

The published Section 6.1.1 instead prints the binary color fact in a clause with $0 \le i < n$, which omits $c_n$ and overlaps the separately represented diagonal color $c_0$. The range above follows arXiv:1607.00813v1, Appendix H, and the published correctness proof, which recovers the prescribed fact when the first coordinate is $0$ and the second is at most $n$.

## Depends on

- [Origin-constrained infinite tiling of the quadrant](fixed-origin-constrained-quadrant-tiling.md)
- [Disjunctive inclusion dependencies](../disjunctive-inclusion-dependencies.md)
- [Answers of a conjunctive query](../../conjunctive-queries/answers-of-a-conjunctive-query.md)
- [Query answering with transitive relations, transitive closure and linear orders](../query-answering-over-transitive-and-ordered-data.md)

## Proof depends on

None.

## Sources

- Antoine Amarilli, Michael Benedikt, Pierre Bourhis and Michael Vanden Boom, "Query answering with transitive and linear-ordered data", *Journal of Artificial Intelligence Research* 63 (2018), pp. 191–264, doi:[10.1613/jair.1.11240](https://doi.org/10.1613/jair.1.11240): Sections 6.1.1–6.1.2, pp. 230–231.
- The authors' arXiv:1607.00813v1 copy ([arXiv](https://arxiv.org/abs/1607.00813v1)), Appendix H, proof of Theorem 9, "Definition of the reduction" and "Correctness proof for the reduction", for the displayed initialization of $F_0$.

# Forcing gadget for width-two fractional and generalized hypertree decompositions

Let $M_1$ and $M_2$ be finite disjoint sets, let $M = M_1 \cup M_2$, and let $a_1, a_2, b_1, b_2, c_1, c_2, d_1, d_2$ be
eight pairwise distinct vertices outside $M$. Let $H = (V(H), E(H))$ be a finite hypergraph with nonempty hyperedges and
no isolated vertices containing the subhypergraph $H_0 = (V_0, E_A \cup E_B \cup E_C)$ on vertex set
$V_0 = \{a_1, a_2, b_1, b_2, c_1, c_2, d_1, d_2\} \cup M$ with edge sets

$$E_A = \bigl\{\{a_1, b_1\} \cup M_1,\; \{a_2, b_2\} \cup M_2,\; \{a_1, b_2\},\; \{a_2, b_1\},\; \{a_1, a_2\}\bigr\},$$

$$E_B = \bigl\{\{b_1, c_1\} \cup M_1,\; \{b_2, c_2\} \cup M_2,\; \{b_1, c_2\},\; \{b_2, c_1\},\; \{b_1, b_2\},\; \{c_1, c_2\}\bigr\},$$

$$E_C = \bigl\{\{c_1, d_1\} \cup M_1,\; \{c_2, d_2\} \cup M_2,\; \{c_1, d_2\},\; \{c_2, d_1\},\; \{d_1, d_2\}\bigr\},$$

such that no vertex in $R = \{a_2, b_1, b_2, c_1, c_2, d_1, d_2\}$ belongs to any hyperedge in
$E(H) \setminus (E_A \cup E_B \cup E_C)$ (the vertex $a_1$ and vertices of $M$ may belong to edges outside $H_0$). Then
every [fractional hypertree decomposition](fractional-hypertree-decompositions-and-width.md)
$(T, (B_u)_{u \in V(T)}, (\gamma_u)_{u \in V(T)})$ of $H$ of width at most $2$ (and in particular every
[generalized hypertree decomposition](../generalized-hypertree-decompositions/generalized-hypertree-decomposition.md) of $H$ of width at most $2$)
has nodes $u_A, u_B, u_C \in V(T)$ such that:

1. $\{a_1, a_2, b_1, b_2\} \subseteq B_{u_A} \subseteq M \cup \{a_1, a_2, b_1, b_2\}$;
2. $B_{u_B} = \{b_1, b_2, c_1, c_2\} \cup M$;
3. $\{c_1, c_2, d_1, d_2\} \subseteq B_{u_C} \subseteq M \cup \{c_1, c_2, d_1, d_2\}$;
4. $u_B$ lies on the unique path in $T$ between $u_A$ and $u_C$.

## Depends on

- [Fractional hypertree decompositions and width](fractional-hypertree-decompositions-and-width.md)
- [Generalized Hypertree Decomposition](../generalized-hypertree-decompositions/generalized-hypertree-decomposition.md)
- [Width](../generalized-hypertree-decompositions/width.md)

## Proof depends on

- [Every clique lies in a bag](../../../../GraphTheory/planar-graphs-and-minors/tree-width/exists-bag-superset.md)

## Sources

- G. Gottlob, M. Lanzinger, R. Pichler and I. Razgon, "Complexity Analysis of Generalized and Fractional Hypertree Decompositions", *Journal of the ACM* 68(5), Article 38 (2021), pp. 38:1–38:50, <https://doi.org/10.1145/3457374>, Lemma 3.1 and its proof (pp. 38:9–38:10).

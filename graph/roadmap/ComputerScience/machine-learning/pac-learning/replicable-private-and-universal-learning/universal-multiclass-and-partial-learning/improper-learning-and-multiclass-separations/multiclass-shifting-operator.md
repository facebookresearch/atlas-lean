# Multiclass shifting operator

The multiclass shifting operator compresses a finite set of label vectors $H \subseteq [p]^n$ downward along a single coordinate by shifting each coordinate-$i$ hyperedge of the one-inclusion hypergraph $G(H)$ onto an initial segment of $[p] = \{0, 1, \dots, p - 1\}$.

Let $n \ge 1$, let $p \ge 2$, identify the finite label set $[p] = \{0, 1, \dots, p - 1\}$ with its standard total order, and let $H \subseteq [p]^n$ be a finite set of label vectors with one-inclusion hypergraph $G(H)$. For a coordinate $i \in \{1, \dots, n\}$ and each restriction $f : \{1, \dots, n\} \setminus \{i\} \to [p]$, the corresponding coordinate-$i$ hyperedge of $G(H)$ is $e_f = \{h \in H : h|_{[n] \setminus \{i\}} = f\}$.

The **multiclass shifting operator** $S_i$ (Brukhim–Carmon–Dinur–Moran–Yehudayoff Definition 18) maps $H$ to $S_i(H) \subseteq [p]^n$ by pushing each nonempty hyperedge $e_f$ downward onto $\{0, 1, \dots, |e_f| - 1\}$:

$$
S_i(H) = \bigcup_{f \in [p]^{[n] \setminus \{i\}}} \bigl\{(f, y) : y \in \{0, 1, \dots, |e_f| - 1\}\bigr\}.
$$

A class $H$ is **shifted** (downward-closed in the product poset $[p]^n$) if $S_i(H) = H$ for every $i \in \{1, \dots, n\}$. Repeatedly applying $S_i$ terminates in finitely many steps at a shifted class because $\sum_{h \in H} \sum_{j=1}^n h(j)$ strictly decreases at every nontrivial shift.

## Depends on

- [One-inclusion hypergraphs, orientations and out-degree](../list-learning-and-multiclass-pseudo-cubes/one-inclusion-hypergraph.md)

## Proof depends on

- [One-inclusion hypergraphs, orientations and out-degree](../list-learning-and-multiclass-pseudo-cubes/one-inclusion-hypergraph.md)

## Sources

- N. Brukhim, D. Carmon, I. Dinur, S. Moran, and A. Yehudayoff, *A characterization of multiclass learnability*, Proceedings of the 63rd IEEE Annual Symposium on Foundations of Computer Science (FOCS 2022), 943–955, Section 3, Definition 18. <https://doi.org/10.1109/FOCS54457.2022.00093>

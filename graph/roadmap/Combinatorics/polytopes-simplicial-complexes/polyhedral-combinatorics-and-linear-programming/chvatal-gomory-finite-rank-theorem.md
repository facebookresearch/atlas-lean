# Finite Chvátal–Gomory rank of rational polyhedra

Every rational polyhedron reaches its integer hull after finitely many rounds of the Chvátal–Gomory elementary closure operator.

Let $n \ge 0$ and let $P \subseteq \mathbb{R}^n$ be a rational polyhedron, with integer hull $P_I = \operatorname{conv}(P \cap \mathbb{Z}^n)$. Then there exists an integer $t \ge 0$ such that

$$
P^{(t)} = P_I.
$$

In particular, if $P \cap \mathbb{Z}^n = \emptyset$, then $P^{(t)} = \emptyset$ for some finite $t \ge 0$. Rationality of $P$ is necessary: applying the same closure formula verbatim to the irrational cone $P = \{(x_1, x_2) \ge 0 : x_2 \le \sqrt{2}\, x_1\}$, every iterate $P^{(t)}$ is closed while $P_I = \{(x_1, x_2) \ge 0 : x_2 < \sqrt{2}\, x_1\} \cup \{(0, 0)\}$ is not closed, so $P^{(t)} \ne P_I$ for all $t$.

## Proof idea

By Meyer's theorem, $P_I$ is a rational polyhedron, so it is defined by finitely many inequalities $c_j^\top x \le d_j$ with $c_j \in \mathbb{Z}^n$ and $d_j \in \mathbb{Z}$ (or $P_I = \emptyset$, handled by reducing the dimension inductively). By polyhedrality of $P'$, each iterate $P^{(k)}$ is a rational polyhedron. Proceed by induction on $\dim(P)$: if $c \in \mathbb{Z}^n$ and $d \in \mathbb{Z}$ satisfy $c^\top x \le d$ on $P_I$, consider the face $F = P \cap \{ x : c^\top x = \delta \}$ where $\delta = \max_{x \in P} c^\top x$ (if finite; when $P_I \ne \emptyset$, $\operatorname{rec}(P) = \operatorname{rec}(P_I)$ guarantees $\delta < \infty$). If $\delta > d$ and $\delta \notin \mathbb{Z}$, a single elementary closure already enforces $c^\top x \le \lfloor \delta \rfloor$. If $\delta > d$ and $\delta \in \mathbb{Z}$, then either $P \subseteq H := \{ x : c^\top x = \delta \}$ (in which case $P_I = \emptyset$, handled by the empty-integer-hull reduction on $\dim(P)$) or $F = P \cap H$ has $\dim(F) < \dim(P)$ with $F_I = \emptyset$. By the induction hypothesis on $F$ and the face-inheritance lemma $(P \cap H)' = P' \cap H$ for rational supporting hyperplanes $H$ (proved directly from TDI systems), $F^{(r)} = P^{(r)} \cap H = \emptyset$ for some $r$, so $\max_{x \in P^{(r)}} c^\top x < \delta$ and one further closure lowers the maximum to at most $\delta - 1$. Repeating finitely many times brings the maximum down to $d$ for every facet inequality of $P_I$.

## Depends on

- [Chvátal–Gomory elementary closure and rank](chvatal-gomory-elementary-closure.md)
- [Meyer's theorem on rational integer hulls](meyer-integer-hull-polyhedrality.md)

## Proof depends on

- [Polyhedrality of the Chvátal–Gomory closure](polyhedrality-of-chvatal-gomory-closure.md)
- [Meyer's theorem on rational integer hulls](meyer-integer-hull-polyhedrality.md)
- [Minkowski–Weyl decomposition theorem for polyhedra](minkowski-weyl-polyhedron-decomposition.md)

## Sources

- V. Chvátal, "Edmonds polytopes and a hierarchy of combinatorial problems", *Discrete Mathematics* 4(4) (1973), 305–337, Theorem 3, <https://doi.org/10.1016/0012-365X(73)90167-2>
- A. Schrijver, "On cutting planes", *Annals of Discrete Mathematics* 9 (1980), 291–296, Theorem 2, <https://doi.org/10.1016/S0167-5060(08)70085-2>
- A. Schrijver, *Theory of Linear and Integer Programming*, Wiley, 1986 (paperback 1998), Ch. 23 (§23.1 and §23.4), <https://www.wiley.com/en-us/Theory+of+Linear+and+Integer+Programming-p-9780471982326>
- M. Conforti, G. Cornuéjols, and G. Zambelli, *Integer Programming*, Graduate Texts in Mathematics 271, Springer, 2014, Ch. 5, <https://doi.org/10.1007/978-3-319-11008-0>

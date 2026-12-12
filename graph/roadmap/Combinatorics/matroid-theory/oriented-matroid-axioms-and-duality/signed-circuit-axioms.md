# Signed-circuit axioms for finite oriented matroids

A finite oriented matroid in circuit form is a finite ground set $E$ together with a family $\mathcal{C}$ of signed sets closed under negation, incomparable in support, and satisfying signed-circuit elimination.

Let $E$ be a finite set. A family $\mathcal{C} \subseteq \{+, -, 0\}^E$ of [signed sets](signed-sets-composition-and-orthogonality.md) is the **signed-circuit family** of a finite **oriented matroid** $M = (E, \mathcal{C})$ if it satisfies:

- **(C0)** $0 \notin \mathcal{C}$.
- **(C1) Symmetry:** $X \in \mathcal{C} \implies -X \in \mathcal{C}$.
- **(C2) Incomparability:** for all $X, Y \in \mathcal{C}$, if $\underline{X} \subseteq \underline{Y}$ then $X = Y$ or $X = -Y$.
- **(C3) Weak signed-circuit elimination:** for all $X, Y \in \mathcal{C}$ with $X \neq -Y$ and every $e \in X^+ \cap Y^-$, there exists $Z \in \mathcal{C}$ such that $Z^+ \subseteq (X^+ \cup Y^+) \setminus \{e\}$ and $Z^- \subseteq (X^- \cup Y^-) \setminus \{e\}$.

A family $\mathcal{C}$ satisfies **strong signed-circuit elimination** **(C3')** if for all $X, Y \in \mathcal{C}$, every $e \in X^+ \cap Y^-$, and every $f \in (X^+ \setminus Y^-) \cup (X^- \setminus Y^+)$ (equivalently $f \in \underline{X} \setminus S(X, Y)$, which automatically forces $X \neq -Y$), there exists $Z \in \mathcal{C}$ such that

$$
Z^+ \subseteq (X^+ \cup Y^+) \setminus \{e\}, \qquad Z^- \subseteq (X^- \cup Y^-) \setminus \{e\}, \qquad \text{and} \qquad f \in \underline{Z}.
$$

Since $f \in (X^+ \setminus Y^-) \cup (X^- \setminus Y^+)$, the sign of $Z$ at $f$ automatically satisfies $Z(f) = X(f)$. When $E = \emptyset$, the empty family $\mathcal{C} = \emptyset$ satisfies (C0)–(C3) and (C3') vacuously. For any finite family of vectors $(v_e)_{e \in E}$ in a real vector space, taking $\mathcal{C}$ to be the sign vectors of support-minimal nonzero linear dependences $\sum_{e \in E} \lambda_e v_e = 0$ yields a finite oriented matroid whose underlying [matroid](../representability-of-matroids/matroids-given-by-rank-functions.md) is the linear dependence matroid of $(v_e)_{e \in E}$.

## Depends on

- [Signed sets, composition, and signed orthogonality](signed-sets-composition-and-orthogonality.md)
- [Matroids](../representability-of-matroids/matroids-given-by-rank-functions.md)

## Proof depends on

None.

## Sources

- Anders Björner, Michel Las Vergnas, Bernd Sturmfels, Neil White, and Günter M. Ziegler, *Oriented Matroids*, 2nd ed., Encyclopedia of Mathematics and Its Applications 46, Cambridge University Press, 1999, §3.2, Definition 3.2.1 and Theorem 3.2.5, <https://doi.org/10.1017/CBO9780511586507>.
- Robert G. Bland and Michel Las Vergnas, "Orientability of matroids", *Journal of Combinatorial Theory, Series B* 24(1) (1978), 94–123, §2, <https://doi.org/10.1016/0095-8956(78)90080-1>.

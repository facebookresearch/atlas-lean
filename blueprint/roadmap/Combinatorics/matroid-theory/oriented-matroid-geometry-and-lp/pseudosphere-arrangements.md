# Pseudosphere arrangements

A signed piecewise-linear arrangement of $(r - 2)$-pseudospheres in $S^{r-1}$ is a finite family of tamely embedded codimension-1 spheres with chosen positive and negative sides whose intersections remain spheres of matching codimension, generalizing central hyperplane arrangements.

Let $r \ge 1$ be an integer, let $S^{r-1} \subset \mathbb{R}^r$ be the standard piecewise-linear (PL) $(r - 1)$-sphere, and let $E$ be a finite index set. A **pseudosphere** in $S^{r-1}$ is a subset $S \subset S^{r-1}$ such that there exists a PL homeomorphism $h \colon S^{r-1} \to S^{r-1}$ mapping $S$ onto the standard equator $S^{r-2} = \{x \in S^{r-1} : x_r = 0\}$ (for $r = 1$, $S^0 = \{-1, +1\}$ and $S^{-1} = \emptyset$). Every pseudosphere $S$ separates $S^{r-1} \setminus S$ into two open connected components $S^+$ and $S^-$ (its open **sides**), whose closures $\overline{S^+} = S^+ \cup S$ and $\overline{S^-} = S^- \cup S$ are closed PL $(r - 1)$-balls; a choice of which side is $S^+$ and which is $S^-$ defines a **signed pseudosphere**.

A finite indexed family $\mathcal{A} = (S_e)_{e \in E}$ of signed $(r - 2)$-pseudospheres in $S^{r-1}$ is a **signed PL arrangement of pseudospheres** (Björner et al., Definition 5.1.3) if it satisfies:

1. **(A1) Spherical intersections:** for every subset $A \subseteq E$, the intersection $S_A := \bigcap_{e \in A} S_e$ is a PL sphere of some dimension $d(A) \in \{-1, 0, \dots, r - 1\}$ (with $S^{-1} = \emptyset$ and $S_\emptyset = S^{r-1}$).
2. **(A2) Transverse separation:** for every $A \subseteq E$ and every $e \in E$ with $S_A \not\subseteq S_e$, the intersection $S_A \cap S_e$ is a PL pseudosphere of dimension $d(A) - 1$ inside $S_A$ whose open complementary sides in $S_A$ are $S_A \cap S_e^+$ and $S_A \cap S_e^-$.
3. **(A3) Side-intersection property:** every intersection of $S_A$ ($A \subseteq E$) with closed sides $\overline{S_e^{\varepsilon_e}}$ ($e \in B \subseteq E$, $\varepsilon_e \in \{+, -\}$) is either a PL sphere or a PL ball.

In the **centrally symmetric** model, one additionally requires $-S_e = S_e$ and $-S_e^+ = S_e^-$ under the antipodal map of $S^{r-1}$. The arrangement $\mathcal{A}$ is **essential** if $\bigcap_{e \in E} S_e = \emptyset$, and **simple** if in addition $S_e \neq S_f$ for all distinct $e, f \in E$. To every point $p \in S^{r-1}$ is associated its [sign vector](../oriented-matroid-axioms-and-duality/signed-sets-composition-and-orthogonality.md) $\sigma_{\mathcal{A}}(p) \in \{+, -, 0\}^E$ defined by $\sigma_{\mathcal{A}}(p)(e) = +$ if $p \in S_e^+$, $-$ if $p \in S_e^-$, and $0$ if $p \in S_e$. Two signed arrangements $\mathcal{A}, \mathcal{A}'$ on $E$ in $S^{r-1}$ are **PL equivalent** if there is a PL homeomorphism $\phi \colon S^{r-1} \to S^{r-1}$ with $\phi(S_e^+) = (S'_e)^+$ and $\phi(S_e^-) = (S'_e)^-$ for every $e \in E$.

## Depends on

- [Signed sets, composition, and signed orthogonality](../oriented-matroid-axioms-and-duality/signed-sets-composition-and-orthogonality.md)

## Proof depends on

None.

## Sources

- Anders Björner, Michel Las Vergnas, Bernd Sturmfels, Neil White, and Günter M. Ziegler, *Oriented Matroids*, 2nd ed., Encyclopedia of Mathematics and Its Applications 46, Cambridge University Press, 1999, §5.1, Definition 5.1.3, <https://doi.org/10.1017/CBO9780511586507>.
- Jon Folkman and Jim Lawrence, "Oriented matroids", *Journal of Combinatorial Theory, Series B* 25(2) (1978), 199–236, §3, <https://doi.org/10.1016/0095-8956(78)90039-4>.

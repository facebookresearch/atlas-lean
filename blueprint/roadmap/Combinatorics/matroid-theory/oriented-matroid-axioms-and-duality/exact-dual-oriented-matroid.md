# Exact dual of a finite oriented matroid

Every finite oriented matroid $M$ of rank $r$ on $n$ elements has a unique dual oriented matroid $M^*$ of rank $n - r$ whose signed circuits are the support-minimal nonzero sign vectors orthogonal to all signed circuits of $M$, satisfying $(M^*)^* = M$ and $\underline{M^*} = (\underline{M})^*$.

Let $M = (E, \mathcal{C})$ be a finite oriented matroid of rank $r$ on a ground set $E$ of cardinality $n$ ($0 \le r \le n$), with chirotope $\{\chi, -\chi\}$. Fix a linear ordering on $E$ and define $\chi^* \colon E^{n-r} \to \{-1, 0, +1\}$ on each $(n - r)$-tuple of distinct elements by

$$
\chi^*(y_1, \dots, y_{n-r}) = \operatorname{sgn}(y_1, \dots, y_{n-r}, x_1, \dots, x_r)\,\chi(x_1, \dots, x_r),
$$

where $(x_1, \dots, x_r)$ is any ordering of $E \setminus \{y_1, \dots, y_{n-r}\}$ and $\operatorname{sgn}$ is the parity of the permutation relative to the fixed ordering of $E$ (with $\chi^* = 0$ on tuples with repeated entries; for $r = n$ this specializes to $\chi^*(\emptyset) = \operatorname{sgn}(\mathbf{x})\,\chi(\mathbf{x})$ for any ordering $\mathbf{x}$ of $E$, and for $r = 0$ to $\chi^*(\mathbf{y}) = \operatorname{sgn}(\mathbf{y})\,\chi(\emptyset)$). Then:

- $\chi^*$ is independent of the choice of ordering of $(x_1, \dots, x_r)$ and satisfies the chirotope axioms (B0)–(B2) of rank $n - r$, defining a unique oriented matroid $M^*$ on $E$ independent of the linear ordering of $E$ up to global sign.
- The signed-circuit family $\mathcal{C}^*$ of $M^*$ (the **signed cocircuits** of $M$) equals the support-minimal nonzero elements of the orthogonal complement of $\mathcal{C}$:

    $$
    \mathcal{C}^* = \min_{\subseteq}(\mathcal{C}^\perp \setminus \{0\}).
    $$

- For every $X \in \mathcal{C}$ and $Y \in \mathcal{C}^*$, the signed orthogonality relation $X \perp Y$ holds.
- The underlying matroid satisfies $\underline{M^*} = (\underline{M})^*$, and duality is an involution: $(M^*)^* = M$, swapping signed circuits and signed cocircuits.

For every independent $(r - 1)$-tuple $(x_1, \dots, x_{r-1})$ spanning a hyperplane $H$ of $\underline{M}$ (when $r \ge 1$), the cocircuit $Y \in \mathcal{C}^*$ with support $E \setminus H$ is given up to sign by $Y(e) = \chi(x_1, \dots, x_{r-1}, e)$ for all $e \in E$.

## Proof idea

Swapping two entries of $(x_1, \dots, x_r)$ negates both $\operatorname{sgn}(y_1, \dots, y_{n-r}, x_1, \dots, x_r)$ and $\chi(x_1, \dots, x_r)$, so $\chi^*$ is well-defined and alternating. Its nonzero $(n - r)$-subsets are the complements of bases of $\underline{M}$, hence the bases of the unoriented dual $(\underline{M})^*$. For $n - r \ge 2$, the 3-term Grassmann–Plücker relation for $\chi^*$ on $n - r - 2$ common elements and four remaining elements reduces by permutation-sign cancellation to the 3-term Grassmann–Plücker relation for $\chi$ on the complementary $r - 2$ elements (and for $n - r \le 1$, (B2) holds automatically or vacuously), so $\chi^*$ is a rank-$(n - r)$ chirotope and $(\chi^*)^* = \pm \chi$ gives $(M^*)^* = M$.

To verify $X \perp Y$ for all $(X, Y) \in \mathcal{C} \times \mathcal{C}^*$ with $\underline{X} \cap \underline{Y} \neq \emptyset$, proceed by induction on $|\underline{X} \cap \underline{Y}| \ge 2$ (a single-element intersection is impossible in any unoriented matroid). When $\underline{X} \cap \underline{Y} = \{e, f\}$, let $(x_2, \dots, x_r)$ be a basis of the hyperplane $H = E \setminus \underline{Y}$ containing $\underline{X} \setminus \{e, f\}$; the circuit–chirotope formula gives

$$
X(e)\,X(f) = -\chi(e, x_2, \dots, x_r)\,\chi(f, x_2, \dots, x_r) = -Y(e)\,Y(f),
$$

so $X \perp Y$. When $|\underline{X} \cap \underline{Y}| \ge 3$, suppose for contradiction that $X(g)Y(g) = +$ for every $g \in \underline{X} \cap \underline{Y}$. Pick distinct $e_0, e_1 \in \underline{X} \cap \underline{Y}$ and extend a basis of the hyperplane $H = E \setminus \underline{Y}$ by $e_0$ to a basis $B$ of $\underline{M}$. The fundamental circuit $C_1 = C(B, e_1)$ meets $\underline{Y}$ only in $\{e_0, e_1\}$, so by the size-2 base case $C_1(e_0)Y(e_0) = -C_1(e_1)Y(e_1)$; orient $C_1$ so that $C_1(e_1) = -X(e_1)$, which forces $C_1(e_0) = X(e_0)$. Applying strong circuit elimination to $X$ and $C_1$ eliminating $e_1$ and keeping a third element $e_2 \in (\underline{X} \cap \underline{Y}) \setminus \{e_0, e_1\}$ yields a signed circuit $X' \in \mathcal{C}$ whose support intersection with $\underline{Y}$ avoids $e_1$, lies inside $\underline{X} \cap \underline{Y}$, and contains $e_2$ (hence is strictly smaller and nonempty) and $X'(g)Y(g) = +$ for all $g \in \underline{X'} \cap \underline{Y}$, contradicting the induction hypothesis. Conversely, every support-minimal nonzero $Y \in \mathcal{C}^\perp$ hits no circuit in size $1$, hence contains a cocircuit of $\underline{M}$ and by minimality equals a unique signed cocircuit up to sign via the fundamental circuits of a complementary basis.

## Depends on

- [Signed sets, composition, and signed orthogonality](signed-sets-composition-and-orthogonality.md)
- [Signed-circuit axioms for finite oriented matroids](signed-circuit-axioms.md)
- [Chirotope and Grassmann–Plücker axioms](chirotope-and-grassmann-plucker-axioms.md)
- [Matroids](../representability-of-matroids/matroids-given-by-rank-functions.md)

## Proof depends on

- [Signed sets, composition, and signed orthogonality](signed-sets-composition-and-orthogonality.md)
- [Equivalence of weak and strong signed-circuit elimination](strong-and-weak-signed-circuit-elimination.md)
- [Cryptomorphic equivalence of signed circuits and chirotopes](cryptomorphic-equivalence-circuits-and-chirotopes.md)
- [Matroids](../representability-of-matroids/matroids-given-by-rank-functions.md)

## Sources

- Anders Björner, Michel Las Vergnas, Bernd Sturmfels, Neil White, and Günter M. Ziegler, *Oriented Matroids*, 2nd ed., Encyclopedia of Mathematics and Its Applications 46, Cambridge University Press, 1999, §3.4 (Theorem 3.4.3) and §3.5 (Proposition 3.5.4 and Theorem 3.5.5), <https://doi.org/10.1017/CBO9780511586507>.
- Robert G. Bland and Michel Las Vergnas, "Orientability of matroids", *Journal of Combinatorial Theory, Series B* 24(1) (1978), 94–123, Theorem 3.1, <https://doi.org/10.1016/0095-8956(78)90080-1>.

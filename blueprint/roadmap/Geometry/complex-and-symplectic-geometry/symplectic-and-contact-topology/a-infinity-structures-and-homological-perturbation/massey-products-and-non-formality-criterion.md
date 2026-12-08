# Triple Massey products and the $A_\infty$ non-formality criterion

When consecutive products of three cohomology classes vanish in an $A_\infty$-category, their triple Massey product is well defined modulo a product indeterminacy subgroup, agrees up to sign with the minimal-model operation $m^3$, and obstructs $A_\infty$-formality whenever it is nonzero.

Let $\mathcal A$ be an $A_\infty$-category over a field $\mathbb K$, and let $[a_1] \in H^{k_1}(\hom_{\mathcal A}(X_0, X_1))$, $[a_2] \in H^{k_2}(\hom_{\mathcal A}(X_1, X_2))$, and $[a_3] \in H^{k_3}(\hom_{\mathcal A}(X_2, X_3))$ be composable cohomology classes satisfying

$$
[a_2] \cdot [a_1] = 0 \in H^{k_1 + k_2}(\hom_{\mathcal A}(X_0, X_2)), \qquad [a_3] \cdot [a_2] = 0 \in H^{k_2 + k_3}(\hom_{\mathcal A}(X_1, X_3)).
$$

1. **Definition of the triple Massey product:** Choose cocycle representatives $a_i$ ($\mu^1(a_i) = 0$) and bounding cochains $b_{12} \in \hom^{k_1 + k_2 - 1}(X_0, X_2)$ and $b_{23} \in \hom^{k_2 + k_3 - 1}(X_1, X_3)$ with $\mu^1(b_{12}) = \mu^2(a_2, a_1)$ and $\mu^1(b_{23}) = \mu^2(a_3, a_2)$. By the $d = 3$ Stasheff relation, the cochain

$$
c = \mu^2(a_3, b_{12}) + \mu^2(b_{23}, a_1) - \mu^3(a_3, a_2, a_1) \in \hom^{k_1 + k_2 + k_3 - 1}(X_0, X_3)
$$

is a $\mu^1$-cocycle. Its **triple Massey product** $\langle [a_3], [a_2], [a_1] \rangle$ is the coset of $[c]$ in the quotient of $H^{k_1 + k_2 + k_3 - 1}(\hom_{\mathcal A}(X_0, X_3))$ by the **indeterminacy subgroup**

$$
I([a_3], [a_2], [a_1]) = [a_3] \cdot H^{k_1 + k_2 - 1}(\hom_{\mathcal A}(X_0, X_2)) + H^{k_2 + k_3 - 1}(\hom_{\mathcal A}(X_1, X_3)) \cdot [a_1].
$$

2. **Minimal-model identification:** For any minimal model $(H(\mathcal A), \{m^d\}_{d \ge 2})$ with $m^1 = 0$, choosing $b_{12} = b_{23} = 0$ shows that the class $-[m^3([a_3], [a_2], [a_1])]$ lies in $\langle [a_3], [a_2], [a_1] \rangle$. In particular, when $I([a_3], [a_2], [a_1]) = 0$, the Massey product is univalued and equals $-[m^3([a_3], [a_2], [a_1])]$.

3. **Non-formality criterion:** Triple Massey products are invariant under $A_\infty$-quasi-equivalences. If $\mathcal A$ is formal, then $0 \in \langle [a_3], [a_2], [a_1] \rangle$ for every composable triple with $[a_2] \cdot [a_1] = 0$ and $[a_3] \cdot [a_2] = 0$; contrapositively, a triple with $0 \notin \langle [a_3], [a_2], [a_1] \rangle$ proves that $\mathcal A$ is not formal.

## Depends on

- [Kadeishvili's minimal-model theorem and the tree formula](kadeishvili-minimal-model-theorem-and-tree-formula.md)

## Proof depends on

- [Kadeishvili's minimal-model theorem and the tree formula](kadeishvili-minimal-model-theorem-and-tree-formula.md)
- [$A_\infty$-functors and quasi-equivalences](a-infinity-functors-and-quasi-equivalences.md)

## Sources

- B. Keller, *Introduction to $A$-infinity algebras and modules*, Homology Homotopy Appl. 3 (2001), 1–35, §3.3, [doi:10.4310/hha.2001.v3.n1.a1](https://doi.org/10.4310/hha.2001.v3.n1.a1).
- A. Polishchuk, *Massey and Fukaya products on elliptic curves*, Adv. Theor. Math. Phys. 4 (2000), 1187–1207, §1.5, [doi:10.4310/atmp.2000.v4.n6.a1](https://doi.org/10.4310/atmp.2000.v4.n6.a1).
- P. Seidel, *Fukaya Categories and Picard–Lefschetz Theory*, European Mathematical Society, 2008, §1a, [doi:10.4171/063](https://doi.org/10.4171/063).

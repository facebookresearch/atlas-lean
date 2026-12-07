# Deletion and contraction minors of oriented matroids

Deletion and contraction of a subset $A$ in a finite oriented matroid $M$ produce finite oriented matroids $M \setminus A$ and $M / A$ on $E \setminus A$, commute on disjoint subsets, and are interchanged by oriented matroid duality.

Let $M = (E, \mathcal{C})$ be a finite oriented matroid with covector system $\mathcal{L}$ and dual $M^* = (E, \mathcal{C}^*)$, and let $A \subseteq E$.

**Deletion.** Define the **deletion** $M \setminus A$ on $E \setminus A$ by the signed-circuit family

$$
\mathcal{C}(M \setminus A) = \{X|_{E \setminus A} : X \in \mathcal{C},\; \underline{X} \cap A = \emptyset\}.
$$

Then $M \setminus A$ is a finite oriented matroid on $E \setminus A$ with underlying matroid $\underline{M} \setminus A$ and covector system

$$
\mathcal{L}(M \setminus A) = \{Y|_{E \setminus A} : Y \in \mathcal{L}\}.
$$

**Contraction.** Define the **contraction** $M / A$ on $E \setminus A$ by the signed-circuit family

$$
\mathcal{C}(M / A) = \min_{\subseteq}\{X|_{E \setminus A} : X \in \mathcal{C},\; \underline{X} \not\subseteq A\}.
$$

Then $M / A$ is a finite oriented matroid on $E \setminus A$ with underlying matroid $\underline{M} / A$ and covector system

$$
\mathcal{L}(M / A) = \{Y|_{E \setminus A} : Y \in \mathcal{L},\; Y|_A = 0\}.
$$

**Duality and commutativity.** For every $A \subseteq E$,

$$
(M \setminus A)^* = M^* / A \qquad \text{and} \qquad (M / A)^* = M^* \setminus A.
$$

For all disjoint subsets $A, B \subseteq E$, $(M \setminus A) \setminus B = M \setminus (A \cup B)$, $(M / A) / B = M / (A \cup B)$, and $(M \setminus A) / B = (M / B) \setminus A$. Any oriented matroid of the form $(M \setminus A) / B$ is a **minor** of $M$.

## Proof idea

For deletion, axioms (C0)–(C3) are inherited directly from $\mathcal{C}$ because restricting to circuits disjoint from $A$ preserves support containment and never introduces elements of $A$ during elimination. For contraction, the family $\mathcal{L}_0$ of restrictions $Y|_{E \setminus A}$ with $Y \in \mathcal{L}$ and $Y|_A = 0$ satisfies (L0)–(L3) because composition and covector elimination preserve vanishing on $A$, defining an oriented matroid $N$ on $E \setminus A$. By orthogonality, $\mathcal{L}_0^\perp$ consists precisely of the restrictions $X|_{E \setminus A}$ of vectors $X \in \mathcal{V}(M) = \mathcal{L}^\perp$, whose support-minimal nonzero elements coincide with $\mathcal{C}(M / A)$, proving $N = M / A$. Comparing $\mathcal{C}(M \setminus A)^\perp$ with $\{Y|_{E \setminus A} : Y \in \mathcal{L}\}$ and dualizing yields $(M \setminus A)^* = M^* / A$ and $(M / A)^* = M^* \setminus A$, and commutativity on disjoint $A, B$ follows immediately from the covector descriptions.

## Depends on

- [Signed-circuit axioms for finite oriented matroids](signed-circuit-axioms.md)
- [Covector, vector, and tope axioms for oriented matroids](covector-and-tope-axioms.md)
- [Exact dual of a finite oriented matroid](exact-dual-oriented-matroid.md)

## Proof depends on

- [Cryptomorphic equivalence of circuits, vectors, covectors, and topes](cryptomorphic-equivalence-circuits-vectors-covectors.md)
- [Exact dual of a finite oriented matroid](exact-dual-oriented-matroid.md)

## Sources

- Anders Björner, Michel Las Vergnas, Bernd Sturmfels, Neil White, and Günter M. Ziegler, *Oriented Matroids*, 2nd ed., Encyclopedia of Mathematics and Its Applications 46, Cambridge University Press, 1999, §3.3 (Propositions 3.3.1, 3.3.2, and 3.3.4) and §3.7 (Proposition 3.7.11), <https://doi.org/10.1017/CBO9780511586507>.
- Robert G. Bland and Michel Las Vergnas, "Orientability of matroids", *Journal of Combinatorial Theory, Series B* 24(1) (1978), 94–123, §4, <https://doi.org/10.1016/0095-8956(78)90080-1>.

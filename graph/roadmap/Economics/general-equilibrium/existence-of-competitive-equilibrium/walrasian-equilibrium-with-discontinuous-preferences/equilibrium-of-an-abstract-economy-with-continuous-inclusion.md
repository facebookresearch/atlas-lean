# Equilibrium of an abstract economy with the continuous inclusion property

An *abstract economy* has finitely many agents $i \in I$; agent $i$ has a set of actions $X_i$, a constraint correspondence $A_i$ and a preference correspondence $P_i$, both from $X = \prod_{i \in I}X_i$ to $X_i$. An *equilibrium* is a point $x^* \in X$ such that, for every $i$, $x^*_i \in A_i(x^*)$ and $A_i(x^*) \cap P_i(x^*) = \emptyset$. Let $\psi_i(x) = A_i(x) \cap P_i(x)$, and use the [continuous inclusion property](continuous-inclusion-property.md).

**Theorem.** Suppose that, for every $i \in I$:

1. $X_i$ is a nonempty compact convex subset of a Euclidean space;
2. $A_i$ has nonempty, convex and closed values and is upper hemicontinuous;
3. $\psi_i$ has the continuous inclusion property at every $x \in X$ with $\psi_i(x) \ne \emptyset$;
4. $x_i \notin \operatorname{co}\psi_i(x)$ for every $x \in X$.

Then the abstract economy has an equilibrium.

## Depends on

- [Continuous inclusion property](continuous-inclusion-property.md)

## Proof depends on

- [Kakutani fixed-point theorem](../../../../Analysis/fixed-point-theory/kakutani-fixed-point-theorem/exists-mem-self.md)

## Proof sketch

A proof must:

- show that $U_i = \{x : \psi_i(x) \ne \emptyset\}$ is open, as a union of the sets $O_x$ of the continuous inclusion property, and take a locally finite closed refinement $\{E^i_k\}$ of the cover of $U_i$ by these sets, choosing $x_k$ with $E^i_k \subseteq O_{x_k}$;
- define $H_i(x)$ as the convex hull of $\bigcup_{k : x \in E^i_k}\operatorname{co}F_{x_k}(x)$ for $x \in U_i$ and as $A_i(x)$ otherwise, and show that $H_i$ has nonempty compact convex values contained in $A_i(x)$, and on $U_i$ in $\operatorname{co}\psi_i(x)$, and is upper hemicontinuous;
- apply the [Kakutani fixed-point theorem](../../../../Analysis/fixed-point-theory/kakutani-fixed-point-theorem/exists-mem-self.md) to $\prod_iH_i$ on the compact convex set $X$ to get $x^* \in \prod_iH_i(x^*)$;
- conclude from assumption 4 that $x^* \notin U_i$ for every $i$, so that $x^*_i \in A_i(x^*)$ and $\psi_i(x^*) = \emptyset$.

## Sources

- W. He and N. C. Yannelis, "Existence of Walrasian equilibria with discontinuous, non-ordered, interdependent and price-dependent preferences", *Economic Theory* 61(3):497–513, 2016, <https://doi.org/10.1007/s00199-015-0875-x>: Section 3.1, the abstract economy and its equilibrium and Theorem 1 with its proof, for finitely many agents with action sets in Euclidean spaces and closed-valued constraint correspondences. Locators are to the published article, read from the copy on the second author's university page, pages 499–501.

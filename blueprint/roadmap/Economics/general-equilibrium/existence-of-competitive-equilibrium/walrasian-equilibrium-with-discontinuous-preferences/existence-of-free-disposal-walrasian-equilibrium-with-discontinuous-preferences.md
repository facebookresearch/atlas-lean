# Existence of free disposal Walrasian equilibrium with discontinuous preferences

Take an [exchange economy with price-dependent preferences](exchange-economy-with-price-dependent-preferences.md) such that, for every agent $i$:

1. $X_i$ is a nonempty compact convex subset of $\mathbb{R}^l_+$;
2. $\psi_i$ has the [continuous inclusion property](continuous-inclusion-property.md) at every $(p, x) \in \Delta \times X$ with $\psi_i(p, x) \ne \emptyset$;
3. $x_i \notin \operatorname{co}\psi_i(p, x)$ for every $(p, x) \in \Delta \times X$.

**Theorem.** The economy has a free disposal Walrasian equilibrium.

## Depends on

- [Exchange economy with price-dependent preferences](exchange-economy-with-price-dependent-preferences.md)
- [Continuous inclusion property](continuous-inclusion-property.md)

## Proof depends on

- [Equilibrium of an abstract economy with the continuous inclusion property](equilibrium-of-an-abstract-economy-with-continuous-inclusion.md)

## Proof sketch

A proof must:

- add a price player $0$ with action set $\Delta$, constraint $A_0 = \Delta$ and preference $P_0(p, x) = \{q \in \Delta : q \cdot z > p \cdot z\}$, where $z = \sum_i(x_i - e_i)$, and give agent $i$ the constraint $A_i(p, x) = B_i(p)$;
- check the hypotheses of [equilibrium of an abstract economy with the continuous inclusion property](equilibrium-of-an-abstract-economy-with-continuous-inclusion.md): the budget correspondences have nonempty (they contain $e_i$), convex and closed values and are upper hemicontinuous on $\Delta$; $\psi_0 = P_0$ has the continuous inclusion property because $(q - p') \cdot \sum_i(x'_i - e_i) > 0$ persists near $(p, x)$, and $p \notin P_0(p, x)$, a convex set;
- from an equilibrium $(p^*, x^*)$, read off $x^*_i \in B_i(p^*)$ and $\psi_i(p^*, x^*) = \emptyset$, and from $P_0(p^*, x^*) = \emptyset$ get $q \cdot z \le p^* \cdot z \le 0$ for all $q \in \Delta$; the unit vectors then give $z \le 0$.

## Sources

- W. He and N. C. Yannelis, "Existence of Walrasian equilibria with discontinuous, non-ordered, interdependent and price-dependent preferences", *Economic Theory* 61(3):497–513, 2016, <https://doi.org/10.1007/s00199-015-0875-x>: Section 4, Theorem 2 and its proof. Locators are to the published article, read from the copy on the second author's university page, pages 505–506.

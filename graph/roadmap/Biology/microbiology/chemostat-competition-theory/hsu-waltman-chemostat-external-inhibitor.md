# Hsu-Waltman two competitors in a chemostat with an external inhibitor

Adding an inhibitor that one competitor detoxifies and that harms the other can produce stable coexistence, bistability or exclusion in the chemostat, decided by two invasion criteria.

Let nutrient $S$, an inhibitor $P$ supplied at concentration $P^0 > 0$, a detoxifying species $x$ and a sensitive species $y$ satisfy $S' = (S^0 - S)D - xf_x(S) - yf_y(S)e^{-\mu P}$, $P' = (P^0 - P)D - \delta x\,P/(K + P)$, $x' = x(f_x(S) - D)$, $y' = y(f_y(S)e^{-\mu P} - D)$, with $S^0, D, \mu, \delta, K > 0$ and Monod uptake $f_\cdot(S) = m_\cdot S/(a_\cdot + S)$. Conservation of nutrient reduces the system to three dimensions, where it is a competitive system with respect to a suitable orthant order.

**Theorem (Hsu and Waltman, 1992).** Let $E_x$ and $E_y$ be the single-species equilibria (when they exist). Their stability is decided by explicit invasion inequalities in terms of break-even concentrations modified by the inhibitor. If both $E_x$ and $E_y$ are invadable, a coexistence equilibrium exists and the system is uniformly persistent; if neither is invadable, the system is bistable, with a separatrix dividing the basins of $E_x$ and $E_y$; if exactly one is invadable, the other attracts all solutions with both species present (generically):

$$
\text{outcome} \in \{\text{coexistence},\ \text{bistability},\ \text{exclusion of } x,\ \text{exclusion of } y\}.
$$

Thus an inhibitor can promote coexistence of two competitors for one nutrient, as predicted for bacteria and antibiotics.

## Depends on

None.

## Proof depends on

- [Global dynamics of the single-species chemostat](../../../Biology/population-dynamics/chemostat/global-dynamics-of-the-single-species-chemostat.md)
- [LaSalle's invariance principle](../../../Dynamics/smooth-dynamics/lasalle-s-invariance-principle/lasalle.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The chemostat model with an external inhibitor and detoxification.
2. Reduction by conservation and the competitive structure of the limiting system.
3. Invasion criteria at semitrivial equilibria and the global classification of outcomes.

## Sources

- [S. B. Hsu and P. Waltman, *Analysis of a model of two competitors in a chemostat with an external inhibitor*, SIAM J. Appl. Math. 52 (1992), 528-540](https://doi.org/10.1137/0152029)
- [R. E. Lenski and S. E. Hattingh, *Coexistence of two competitors on one resource and one inhibitor: a chemostat model based on bacteria and antibiotics*, J. Theor. Biol. 122 (1986), 83-93](https://doi.org/10.1016/S0022-5193%2886%2980226-0)

# Simple dominance is weak dominance in every indistinguishable game

A game $\Gamma'$ is *indistinguishable* from $\Gamma$ for agent $i$ at $I^*$ if there is an injection $\lambda$ from the [planning horizon](planning-horizons-and-simple-dominance.md) $\mathcal I_{iI^*}$ in $\Gamma$ into $\mathcal I_i$ in $\Gamma'$ that preserves precedence, with, for each $I \in \mathcal I_{iI^*}$, a bijection $\eta_I$ from $A(I)$ onto the actions at $\lambda(I)$ such that an outcome is possible after $a$ at $I$ exactly when it is possible after $\eta_I(a)$ at $\lambda(I)$. Then a strategic plan $S_{iI^*}$ is simply dominant at $I^*$ if and only if, in every game indistinguishable from $\Gamma$ for $i$ at $I^*$, in the continuation game from $\lambda(I^*)$, every strategy choosing $\eta_I(S_{iI^*}(I))$ at each $\lambda(I)$ weakly dominates every strategy not choosing $\eta_{I^*}(S_{iI^*}(I^*))$ at $\lambda(I^*)$. Here a strategy *weakly dominates* another in a continuation game if, whatever strategies the other players follow, following it leads to outcomes weakly better for $i$ than following the other.

## Depends on

- [Planning horizons and simple dominance](planning-horizons-and-simple-dominance.md)

## Proof depends on

None.

## Sources

- Marek Pycia and Peter Troyan, "A Theory of Simplicity in Games and Mechanism Design", Econometrica 91(4) (2023), 1495–1526, doi:10.3982/ECTA16310, Section 3.4, Theorem 3 (p. 1506); proof in Appendix A.3 (p. 1520).

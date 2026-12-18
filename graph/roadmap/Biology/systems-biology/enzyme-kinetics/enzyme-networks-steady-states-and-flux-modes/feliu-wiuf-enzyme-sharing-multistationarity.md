# Feliu-Wiuf theorem: enzyme sharing between modification cycles is necessary for multistationarity in cascades

In cascades and multisite systems built from Michaelis-Menten modification cycles, multiple steady states require some enzyme to be shared between different modifications; without sharing the steady state is unique in each class.

Let a post-translational modification system be composed of modification cycles in which each conversion of a substrate form is catalysed by an enzyme through a Michaelis-Menten mechanism $S+E\rightleftharpoons ES\to S'+E$, with mass-action kinetics, in the source's class of cascades and multisite systems. Say that an enzyme is shared if it catalyses two or more distinct conversions.

**Theorem (Feliu and Wiuf, 2012).** Under the hypotheses above, if no enzyme is shared, then for all positive rate constants each stoichiometric compatibility class contains at most one positive steady state, and the network is injective in the source's sense; examples show that sharing an enzyme can create multistationarity:

$$
\text{no shared enzyme}\ \implies\ \#\bigl(\text{positive steady states in each class}\bigr)\le1 .
$$

The proof shows that the determinant of the Jacobian, with conservation laws substituted, has constant sign on the positive orthant, which by the determinant criterion for injectivity excludes multiple steady states.

## Depends on

None.

## Proof depends on

- [Determinant criterion for injectivity of reaction networks under power-law kinetics](../../../../Biology/systems-biology/reaction-network-structure/multistationarity-of-extended-and-semi-open-networks/injectivity-and-multistationarity/determinant-criteria-for-injectivity-of-reaction-networks/determinant-criterion-for-injectivity-under-power-law-kinetics.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Modification cycles, cascades, multisite systems and the notion of shared enzymes.
2. Injectivity criterion via the sign of the Jacobian determinant on stoichiometric classes.
3. Proof that unshared-enzyme structures give sign-definite determinants.
4. Examples of multistationarity created by shared enzymes.

## Sources

- [E. Feliu and C. Wiuf, *Enzyme-sharing as a cause of multi-stationarity in signalling systems*, Journal of the Royal Society Interface 9(71) (2012), 1224-1232.](https://doi.org/10.1098/rsif.2011.0664)

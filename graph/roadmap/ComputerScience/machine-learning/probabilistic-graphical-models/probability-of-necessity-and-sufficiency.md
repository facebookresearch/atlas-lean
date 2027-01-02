# Probability of necessity and sufficiency

In a finite recursive structural causal model, let $X$ and $Y$ be distinct endogenous variables with value sets $\{0,1\}$. Equip the exogenous assignments $u$ with a probability law $P$. For each $a\in\{0,1\}$, let $Y_a(u)$ be the value of $Y$ at assignment $u$ after replacing only the equation for $X$ by $X=a$. The probability of necessity and sufficiency is

$$
\mathrm{PNS}=P(Y_1=1,Y_0=0),
$$

where the two responses are evaluated at the same exogenous assignment.

## Depends on

- [Finite recursive structural causal model](finite-recursive-structural-causal-model.md)

## Proof depends on

None.

## Sources

- J. Tian and J. Pearl, "Probabilities of Causation: Bounds and Identification," Annals of Mathematics and Artificial Intelligence 28 (2000), 287–313, technical report R-271-A (February 2000), Section 3, Definition 9, Eq. (12).

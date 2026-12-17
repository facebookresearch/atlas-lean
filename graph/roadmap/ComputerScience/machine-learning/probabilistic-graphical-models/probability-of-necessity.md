# Probability of necessity

In a finite recursive structural causal model, let $X$ and $Y$ be distinct endogenous variables with value sets $\{0,1\}$. Equip the exogenous assignments $u$ with a probability law $P$, and let $X(u)$ and $Y(u)$ be the values from the original equations. Let $Y_0(u)$ be the value of $Y$ at the same $u$ after replacing only the equation for $X$ by $X=0$. If $P(X=1,Y=1)>0$, the probability of necessity is

$$
\mathrm{PN}=P(Y_0=0\mid X=1,Y=1).
$$

It is undefined when $P(X=1,Y=1)=0$.

## Depends on

- [Finite recursive structural causal model](finite-recursive-structural-causal-model.md)

## Proof depends on

None.

## Sources

- J. Tian and J. Pearl, "Probabilities of Causation: Bounds and Identification," Annals of Mathematics and Artificial Intelligence 28 (2000), 287–313, technical report R-271-A (February 2000), Section 3, Definition 7, Eq. (10).

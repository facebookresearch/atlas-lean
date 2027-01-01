# Factual–counterfactual consistency

Let $X$ and $Y$ be distinct endogenous variables in a finite recursive structural causal model. For an exogenous assignment $u$, let $X(u)$ and $Y(u)$ be the values given by the original equations. For $a$ in the value set of $X$, let $Y_a(u)$ be the value of $Y$ at the same assignment $u$ after replacing only the equation for $X$ by $X=a$. Then for every $u$ and every such $a$,

$$
X(u)=a\quad\Longrightarrow\quad Y_a(u)=Y(u).
$$

## Depends on

- [Finite recursive structural causal model](finite-recursive-structural-causal-model.md)

## Proof depends on

None.

## Sources

- J. Tian and J. Pearl, "Probabilities of Causation: Bounds and Identification," Annals of Mathematics and Artificial Intelligence 28 (2000), 287–313, technical report R-271-A (February 2000), Section 2, Definition 4 and Eqs. (3)–(4); Section 3, Eq. (14).

# Finite recursive structural causal model

A finite recursive structural causal model has disjoint finite sets $U$ and $V$ of exogenous and endogenous variables. Each variable $Z\in U\cup V$ has a finite nonempty value set $D_Z$. For each $W\in V$, the model specifies a structural function from $\bigl(\prod_{Z\in U}D_Z\bigr)\times\bigl(\prod_{Z\in V\setminus\{W\}}D_Z\bigr)$ to $D_W$ that determines the value of $W$. An empty product is a singleton. The graph on $V$ has an edge $Z\to W$ exactly when $Z\ne W$ and changing only the input at $Z$ can change the output of the function for $W$. The graph is required to be acyclic. Thus, for a fixed assignment to $U$, the endogenous values are uniquely determined by evaluating the functions with each parent before its children.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. Tian and J. Pearl, "Probabilities of Causation: Bounds and Identification," Annals of Mathematics and Artificial Intelligence 28 (2000), 287–313, technical report R-271-A (February 2000), Section 2, Definition 1, footnote 2, and the discussion following Eq. (3).

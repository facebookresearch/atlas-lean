# Aizerman–Malishevski: path independence is multi-order maximization

On a finite set, a choice function is path independent exactly when it selects the options that are best for at least one of finitely many linear orders, as if several rationales each nominate a winner.

**Setting.** Let $X$ be a finite nonempty set and $C$ a choice function on its nonempty subsets. For a linear order $\succ$ on $X$ and nonempty $A \subseteq X$, let $\max(A, \succ)$ be the $\succ$-greatest element of $A$.

**Theorem (Aizerman and Malishevski 1981).** The choice function $C$ is path independent if and only if there are linear orders $\succ_1, \dots, \succ_k$ on $X$ with

$$
C(A) = \{\max(A, \succ_1), \dots, \max(A, \succ_k)\} \quad \text{for every nonempty } A \subseteq X.
$$

**Remarks.** Such choice functions are called pseudo-rationalizable. Moulin's survey gives bounds on the number $k$ of orders needed.

## Depends on

- [Path-independent choice function](path-independent-choice-function.md)

## Proof depends on

- [Path-independent choice function](path-independent-choice-function.md)
- [Path independence is Chernoff plus outcast](plott-path-independence.md)

## Expansion

- If $C$ is a union of maximizers, each maximizer of $T$ lying in $S \subseteq T$ is a maximizer of $S$, giving Chernoff, and $C(T) \subseteq S$ gives outcast; path independence follows.
- Conversely, for each menu $A$ and each $x \in C(A)$ build a linear order whose maximum on every menu is chosen, ranking $x$ first among $A$ and using Chernoff and outcast to complete it.
- Finitely many menus and chosen elements give finitely many orders whose maximizers exhaust $C$.

## Sources

- [Aizerman, M. A. and Malishevski, A. V. (1981). General theory of best variants choice: some aspects. IEEE Transactions on Automatic Control 26, 1030-1040.](https://doi.org/10.1109/tac.1981.1102777)
- [Moulin, H. (1985). Choice functions over a finite set: a summary. Social Choice and Welfare 2, 147-160.](https://doi.org/10.1007/bf00437315)

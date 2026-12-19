# Path independence is Chernoff plus outcast

A choice function on finite menus is path independent exactly when it obeys the Chernoff contraction condition and the outcast condition that removing unchosen options never changes the choice.

**Setting.** Let $C$ be a choice function on the nonempty finite subsets of a set $X$. It satisfies the *Chernoff (heritage) condition* if $S \subseteq T$ implies $C(T) \cap S \subseteq C(S)$, and the *outcast condition* if $C(T) \subseteq S \subseteq T$ implies $C(S) = C(T)$.

**Theorem (Plott 1973; Aizerman and Malishevski 1981).** The choice function $C$ is path independent if and only if it satisfies the Chernoff and outcast conditions.

**Remarks.** If Chernoff and outcast hold, set $T = A \cup B$ and $S = C(A) \cup C(B)$: Chernoff gives $C(T) \subseteq S \subseteq T$ and outcast gives $C(S) = C(T)$. Conversely, path independence applied to $T = S \cup (T \setminus S)$ yields Chernoff; if $C(T) \subseteq S \subseteq T$ then Chernoff gives $C(T) \subseteq C(S)$, and path independence gives $C(T) = C(C(S) \cup C(T)) = C(C(S)) = C(S)$.

## Depends on

- [Path-independent choice function](path-independent-choice-function.md)

## Proof depends on

- [Path-independent choice function](path-independent-choice-function.md)

## Sources

- [Plott, C. R. (1973). Path independence, rationality, and social choice. Econometrica 41, 1075.](https://doi.org/10.2307/1914037)
- [Aizerman, M. A. and Malishevski, A. V. (1981). General theory of best variants choice: some aspects. IEEE Transactions on Automatic Control 26, 1030-1040.](https://doi.org/10.1109/tac.1981.1102777)

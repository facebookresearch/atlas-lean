# The swaps index recovers a monotone preference

Let $X$ be a finite set. An *observation* is a pair $(A, a)$ with $A \subseteq X$ and $a \in A$. A *collection of observations* $f$ assigns to each observation a number $f(A, a) \ge 0$ with $\sum_{(A, a)} f(A, a) = 1$ (the relative frequency of facing $A$ and choosing $a$). A *preference* is a strict linear order $P$ on $X$. The *swaps index* and the *swaps preferences* of $f$ are

$$I_S(f) = \min_P \sum_{(A, a)} f(A, a)\, \big|\{x \in A : x \mathrel{P} a\}\big|, \qquad P_S(f) \in \arg\min_P \sum_{(A, a)} f(A, a)\, \big|\{x \in A : x \mathrel{P} a\}\big|,$$

the minimum taken over strict linear orders on $X$. The collection $f$ is *$P$-monotone* if $x \mathrel{P} y$ implies $\sum_{A \supseteq \{x, y\}} f(A, x) \ge \sum_{A \supseteq \{x, y\}} f(A, y)$, strictly whenever $\sum_{a \in \{x, y\}} f(\{x, y\}, a) > 0$.

**Theorem.** If $f$ is $P$-monotone, then $P$ is a swaps preference of $f$. If moreover $\sum_{a \in A} f(A, a) > 0$ for every menu $A$, then $P$ is the unique swaps preference of $f$.

## Depends on

None.

## Proof depends on

None: the proof uses only the definitions on this page.

## Sources

- J. Apesteguia and M. A. Ballester, "A measure of rationality and welfare", *Journal of Political Economy* 123(6) (2015), <https://doi.org/10.1086/683838>, Section II (observations, collections of observations, preferences, the swaps index and swaps preferences) and the recovery analysis that follows (P-monotonicity, Theorem 1 with its proof by adjacent transpositions). The source describes $f(A, a)$ as "a positive real value" while its conditions $f(A, a) > 0$ show that zero frequencies are allowed; the page writes $f(A, a) \ge 0$.

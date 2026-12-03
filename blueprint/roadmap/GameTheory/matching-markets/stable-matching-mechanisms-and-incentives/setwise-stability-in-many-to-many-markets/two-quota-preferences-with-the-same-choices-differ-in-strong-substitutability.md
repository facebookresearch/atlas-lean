# Two quota preferences with the same choices differ in strong substitutability

Let a firm in a [many-to-many matching](../../many-to-many-stability/many-to-many-matching-pairwise-and-setwise-stability.md) market have workers $w_1, w_2, w_3, w_4$, ranked individually in this order, and a quota of two, so only sets of at most two workers are acceptable. Consider the two rankings of the acceptable sets, from best to worst:

$$P_1 :\ w_1w_2,\ w_1w_3,\ w_1w_4,\ w_2w_3,\ w_2w_4,\ w_3w_4,\ w_1,\ w_2,\ w_3,\ w_4,$$

$$P_2 :\ w_1w_2,\ w_1w_3,\ w_2w_3,\ w_1w_4,\ w_2w_4,\ w_3w_4,\ w_1,\ w_2,\ w_3,\ w_4,$$

with all other nonempty sets worse than $\emptyset$. Call a preference *strongly substitutable on choices* if, for all sets $S, S'$ with $\mathrm{Ch}(S) = S$, $\mathrm{Ch}(S') = S'$ and $S' \mathrel{P} S$, and every worker $b$, $b \in \mathrm{Ch}(S' \cup \{b\})$ implies $b \in \mathrm{Ch}(S \cup \{b\})$. Then:

1. both preferences have the same choices, and both are substitutable;
2. $P_1$ is not [strongly substitutable](strongly-substitutable-preferences.md), and not even strongly substitutable on choices;
3. $P_2$ is strongly substitutable on choices.

## Depends on

- [Strongly substitutable preferences](strongly-substitutable-preferences.md)

## Proof depends on

None beyond the statement prerequisites.

*Choices.* In both lists the best pair inside any set of at least two workers is its two individually best workers. So for both preferences $\mathrm{Ch}(S)$ is the set of the two best workers of $S$, or $S$ itself if $|S| \le 1$.

*Substitutability.* If $b$ is among the two best workers of $S' \cup \{b\}$ and $S \subseteq S'$, then $b$ has no more workers above it in $S \cup \{b\}$, so it is among the two best there.

*$P_1$.* $\{w_1, w_4\} \mathrel{P_1} \{w_2, w_3\}$, both sets are choice-closed, and $w_4 \in \mathrm{Ch}(\{w_1, w_4\})$. But $\mathrm{Ch}(\{w_2, w_3, w_4\}) = \{w_2, w_3\}$.

*$P_2$.* Let $S, S'$ be choice-closed with $S' \mathrel{P_2} S$, and $b \in \mathrm{Ch}(S' \cup \{b\})$.

- If $b \in S$ or $|S| \le 1$, then $\mathrm{Ch}(S \cup \{b\})$ contains $b$ at once. So let $S$ be a pair not containing $b$. As pairs are ranked above singletons, $S'$ is a pair too.
- Along the list of pairs in $P_2$, the individually worse member is $w_2, w_3, w_3, w_4, w_4, w_4$, never improving. So the worse member of $S'$ is at least as good as the worse member of $S$.
- If $b \notin S'$, then $b$ is better than the worse member of $S'$. If $b \in S'$, then $b$ is at least as good as that member. Either way $b$ is at least as good as the worse member of $S$, and differs from it, so it is better.
- Hence $b$ is among the two best workers of $S \cup \{b\}$.

## Sources

- Federico Echenique and Jorge Oviedo, "A theory of stability in many-to-many matching markets", Theoretical Economics 1(2) (2006), 233–273, Section 6.2, Remark 6.7, and Section 6.3, Example 6.8. <http://econtheory.org/ojs/index.php/te/article/viewFile/2006233/614/23>

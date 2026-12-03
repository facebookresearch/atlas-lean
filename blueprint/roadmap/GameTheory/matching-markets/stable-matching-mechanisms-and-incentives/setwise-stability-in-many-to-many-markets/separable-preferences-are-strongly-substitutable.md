# Separable preferences are strongly substitutable

Let an agent $a$ in a [many-to-many matching](../../many-to-many-stability/many-to-many-matching-pairwise-and-setwise-stability.md) market have a *separable* preference: for every set $S$ of potential partners and every $b$, $S \cup \{b\} \mathrel{P(a)} S \setminus \{b\}$ if and only if $\{b\} \mathrel{P(a)} \emptyset$, that is, $b$ is acceptable. Then $\mathrm{Ch}(S, P(a))$ is the set of acceptable members of $S$, and $P(a)$ is [strongly substitutable](strongly-substitutable-preferences.md).

## Depends on

- [Strongly substitutable preferences](strongly-substitutable-preferences.md)

## Proof depends on

None beyond the statement prerequisites.

*The choice.* Let $A$ be the set of acceptable members of $S$, and let $T \subseteq S$ differ from $A$. Adding a missing acceptable member, or removing an unacceptable one, makes the set strictly better by separability. Doing so one member at a time leads from $T$ to $A$ in finitely many strict improvements, so $A \mathrel{P(a)} T$ by transitivity. Hence $\mathrm{Ch}(S, P(a)) = A$.

*Strong substitutability.* If $b \in \mathrm{Ch}(S' \cup \{b\}, P(a))$ for some $S'$, then $b$ is acceptable, so $b \in \mathrm{Ch}(S \cup \{b\}, P(a))$ for every $S$.

## Sources

- Federico Echenique and Jorge Oviedo, "A theory of stability in many-to-many matching markets", Theoretical Economics 1(2) (2006), 233–273, Section 6.3, the discussion of separability. <http://econtheory.org/ojs/index.php/te/article/viewFile/2006233/614/23>

# Strongly substitutable preferences are substitutable

In a [many-to-many matching](../../many-to-many-stability/many-to-many-matching-pairwise-and-setwise-stability.md) market, every [strongly substitutable](strongly-substitutable-preferences.md) preference is substitutable.

## Depends on

- [Strongly substitutable preferences](strongly-substitutable-preferences.md)

## Proof depends on

None beyond the statement prerequisites.

Let $S \subseteq S'$ and $b \in C' = \mathrm{Ch}(S' \cup \{b\}, P(a))$. As $S \cup \{b\} \subseteq S' \cup \{b\}$, $C'$ is weakly preferred to $S \cup \{b\}$.

- If $C' = S \cup \{b\}$, then $S \cup \{b\}$ is the best subset of a larger set, so $\mathrm{Ch}(S \cup \{b\}, P(a)) = S \cup \{b\} \ni b$.
- Otherwise $C' \mathrel{P(a)} S \cup \{b\}$. As $b \in \mathrm{Ch}(C' \cup \{b\}, P(a)) = C'$, strong substitutability applied to $C'$ and $S \cup \{b\}$ gives $b \in \mathrm{Ch}(S \cup \{b\}, P(a))$.

## Sources

- Federico Echenique and Jorge Oviedo, "A theory of stability in many-to-many matching markets", Theoretical Economics 1(2) (2006), 233–273, Section 6.2, Proposition 6.3 and its proof. <http://econtheory.org/ojs/index.php/te/article/viewFile/2006233/614/23>

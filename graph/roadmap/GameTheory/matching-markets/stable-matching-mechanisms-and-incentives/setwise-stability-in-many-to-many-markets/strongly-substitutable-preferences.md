# Strongly substitutable preferences

In a [finite many-to-many matching market](../../many-to-many-stability/many-to-many-matching/definitions/market.md), an agent's preference $P(a)$ is *strongly substitutable* if, for all sets $S, S'$ of possible partners of $a$ with $S' \mathrel{P(a)} S$ and every possible partner $b$,

$$b \in \mathrm{Ch}(S' \cup \{b\}, P(a)) \implies b \in \mathrm{Ch}(S \cup \{b\}, P(a)).$$

So a partner chosen when added to a better set is also chosen when added to a worse one. Substitutability asks this only when $S \subseteq S'$. A preference profile is strongly substitutable if every agent's preference is.

## Depends on

- [Many-to-many matching market](../../many-to-many-stability/many-to-many-matching/definitions/market.md)
- [Choice of a partner set](../../many-to-many-stability/many-to-many-matching/definitions/choice.md)
- [Substitutable preference over partner sets](../../many-to-many-stability/many-to-many-matching/definitions/substitutable-preference.md)

## Proof depends on

None: a definition has no proof.

## Sources

- Federico Echenique and Jorge Oviedo, "A theory of stability in many-to-many matching markets", Theoretical Economics 1(2) (2006), 233–273, Section 6.2, Definition 6.2. <http://econtheory.org/ojs/index.php/te/article/viewFile/2006233/614/23>

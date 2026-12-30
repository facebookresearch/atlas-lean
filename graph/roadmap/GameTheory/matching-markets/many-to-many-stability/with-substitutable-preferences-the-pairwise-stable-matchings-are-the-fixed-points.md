# With substitutable preferences the pairwise stable matchings are the fixed points

In a [finite many-to-many matching market](many-to-many-matching/definitions/market.md) in which every agent's preference is substitutable,

$$S(P) = S^*(P) = \mathcal E(P),$$

so the pairwise stable matchings are exactly the fixed points of [the operator $T$](fixed-point-operator-of-many-to-many-matching/operator.md) and the [stable\* matchings](strongly-pairwise-stable-many-to-many-matchings.md).

## Depends on

- [Substitutable preference over partner sets](many-to-many-matching/definitions/substitutable-preference.md)
- [The fixed-point set of the many-to-many operator](fixed-point-operator-of-many-to-many-matching/fixed-point-set.md)
- [Strongly pairwise stable many-to-many matchings](strongly-pairwise-stable-many-to-many-matchings.md)

## Proof depends on

- [Fixed points are strongly pairwise stable, and strong pairwise stability implies pairwise stability](fixed-points-are-strongly-pairwise-stable-and-strong-pairwise-stability-implies-pairwise-stability.md)
- [With substitutable workers, strongly pairwise stable matchings are fixed points](with-substitutable-workers-strongly-pairwise-stable-matchings-are-fixed-points.md)

By the two statements above, $\mathcal E(P) \subseteq S^*(P) \subseteq S(P)$ and $S^*(P) = \mathcal E(P)$. It remains to show $S(P) \subseteq \mathcal E(P)$.

Let $\mu$ be an individually rational matching not in $\mathcal E(P)$. Then $\mu \notin S^*(P)$, so some $(B, f)$ blocks\* $\mu$. Pick $w' \in B$. Then $w' \notin \mu(f)$, and $f \in \mathrm{Ch}(\mu(w') \cup \{f\}, P(w'))$. Also $w' \in \mathrm{Ch}(\mu(f) \cup B, P(f))$ and $\mu(f) \cup \{w'\} \subseteq \mu(f) \cup B$, so substitutability of $P(f)$ gives $w' \in \mathrm{Ch}(\mu(f) \cup \{w'\}, P(f))$. So $(w', f)$ is a pairwise block, and $\mu \notin S(P)$.

## Sources

- Federico Echenique and Jorge Oviedo, "A theory of stability in many-to-many matching markets", Theoretical Economics 1(2) (2006), 233–273, Section 6.1, the first part of Theorem 6.1(ii), and Section 11, Lemma 11.8 and its proof. <http://econtheory.org/ojs/index.php/te/article/viewFile/2006233/614/23>

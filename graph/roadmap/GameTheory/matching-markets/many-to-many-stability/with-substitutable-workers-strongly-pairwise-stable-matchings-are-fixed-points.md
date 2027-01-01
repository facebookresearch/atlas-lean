# With substitutable workers, strongly pairwise stable matchings are fixed points

In a [finite many-to-many matching market](many-to-many-matching/definitions/market.md) in which every worker's preference is substitutable,

$$S^*(P) = \mathcal E(P),$$

with the [stable\* matchings](strongly-pairwise-stable-many-to-many-matchings.md) and the [fix-point set](fixed-point-operator-of-many-to-many-matching/fixed-point-set.md). Firms' preferences are arbitrary.

## Depends on

- [Substitutable preference over partner sets](many-to-many-matching/definitions/substitutable-preference.md)
- [The fixed-point set of the many-to-many operator](fixed-point-operator-of-many-to-many-matching/fixed-point-set.md)
- [Strongly pairwise stable many-to-many matchings](strongly-pairwise-stable-many-to-many-matchings.md)

## Proof depends on

- [Fixed points are strongly pairwise stable, and strong pairwise stability implies pairwise stability](fixed-points-are-strongly-pairwise-stable-and-strong-pairwise-stability-implies-pairwise-stability.md)

The inclusion $\mathcal E(P) \subseteq S^*(P)$ holds in general. Let $\mu \in S^*(P)$.

- If $w \in \mu(f)$, then $f \in \mu(w)$, and individual rationality gives $\mathrm{Ch}(\mu(w) \cup \{f\}, P(w)) = \mu(w) \ni f$, so $w \in U(f, \mu)$. Hence $\mu(f) \subseteq U(f, \mu)$, and in the same way $\mu(w) \subseteq V(w, \mu)$.
- If a choice $C = \mathrm{Ch}(U(f, \mu), P(f))$ lies inside $\mu(f)$, then $C = \mathrm{Ch}(\mu(f), P(f)) = \mu(f)$. The same holds for workers.

*Firms.* Suppose $C = (T\mu)(f) \ne \mu(f)$. Then $B = C \setminus \mu(f)$ is nonempty, and $\mu(f) \cup B$ lies between $C$ and $U(f, \mu)$, so $\mathrm{Ch}(\mu(f) \cup B, P(f)) = C \supseteq B$. Each $w \in B \subseteq U(f, \mu)$ has $f \in \mathrm{Ch}(\mu(w) \cup \{f\}, P(w))$. So $(B, f)$ blocks\* $\mu$, a contradiction. Hence $(T\mu)(f) = \mu(f)$ for every firm.

*Workers.* Suppose $G = (T\mu)(w) \ne \mu(w)$, and pick $f \in G \setminus \mu(w)$, so that $w \notin \mu(f)$.

- As $f \in V(w, \mu)$, $w \in \mathrm{Ch}(\mu(f) \cup \{w\}, P(f))$.
- As $f \in \mathrm{Ch}(V(w, \mu), P(w))$ and $\mu(w) \cup \{f\} \subseteq V(w, \mu)$, substitutability of $P(w)$ gives $f \in \mathrm{Ch}(\mu(w) \cup \{f\}, P(w))$.
- So $(\{w\}, f)$ blocks\* $\mu$, a contradiction. Hence $(T\mu)(w) = \mu(w)$ for every worker, and $\mu \in \mathcal E(P)$.

## Sources

- Federico Echenique and Jorge Oviedo, "A theory of stability in many-to-many matching markets", Theoretical Economics 1(2) (2006), 233–273, Section 6.1, Theorem 6.1(i), and Section 11, Lemma 11.6 and its proof. <http://econtheory.org/ojs/index.php/te/article/viewFile/2006233/614/23>

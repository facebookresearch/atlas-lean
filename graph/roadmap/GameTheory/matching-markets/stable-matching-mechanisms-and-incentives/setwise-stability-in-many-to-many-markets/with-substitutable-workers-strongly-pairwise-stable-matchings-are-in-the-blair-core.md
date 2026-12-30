# With substitutable workers, strongly pairwise stable matchings are in the Blair core

In a [finite many-to-many matching market](../../many-to-many-stability/many-to-many-matching/definitions/market.md) in which every worker's preference is substitutable, every [stable\* matching](../../many-to-many-stability/strongly-pairwise-stable-many-to-many-matchings.md) lies in the [Blair core](the-blair-core-of-many-to-many-matching.md). Hence the fix-point set $\mathcal E(P) = S^*(P)$ is contained in the Blair core.

## Depends on

- [Substitutable preference over partner sets](../../many-to-many-stability/many-to-many-matching/definitions/substitutable-preference.md)
- [Strongly pairwise stable many-to-many matchings](../../many-to-many-stability/strongly-pairwise-stable-many-to-many-matchings.md)
- [The Blair core of many-to-many matching](the-blair-core-of-many-to-many-matching.md)

## Proof depends on

- [With substitutable workers, strongly pairwise stable matchings are fixed points](../../many-to-many-stability/with-substitutable-workers-strongly-pairwise-stable-matchings-are-fixed-points.md)

Let $\mu \in S^*(P)$, and suppose $\langle W', F', \hat\mu \rangle$ is a Blair block of $\mu$. As $\mu$ is individually rational, $\hat\mu(s) \succ^B_s \mu(s)$ means that $\mathrm{Ch}(\mu(s) \cup \hat\mu(s), P(s)) = \hat\mu(s)$ is not inside $\mu(s)$, since otherwise it would equal $\mathrm{Ch}(\mu(s), P(s)) = \mu(s)$.

*A firm changes.* If the strictly improving member is a worker $w$, pick $f \in \hat\mu(w) \setminus \mu(w)$. Then $f \in F'$ and $w \in \hat\mu(f) \setminus \mu(f)$, so $\hat\mu(f) \ne \mu(f)$. So in every case some firm $f \in F'$ has $\hat\mu(f) \ne \mu(f)$, hence $\hat\mu(f) \succ^B_f \mu(f)$.

*A block\*.* Let $B = \hat\mu(f) \setminus \mu(f)$.

- $B$ is nonempty by the remark above, and $B \cap \mu(f) = \emptyset$.
- $\hat\mu(f) = \mathrm{Ch}(\mu(f) \cup \hat\mu(f), P(f))$ lies in $\mu(f) \cup B$, so $\mathrm{Ch}(\mu(f) \cup B, P(f)) = \hat\mu(f) \supseteq B$.
- Each $w \in B$ has $f \in \hat\mu(w) \setminus \mu(w)$, so $\hat\mu(w) \ne \mu(w)$ and $\hat\mu(w) = \mathrm{Ch}(\mu(w) \cup \hat\mu(w), P(w))$. Substitutability of $P(w)$ gives $f \in \mathrm{Ch}(\mu(w) \cup \{f\}, P(w))$.
- So $(B, f)$ blocks\* $\mu$, a contradiction.

## Sources

- Federico Echenique and Jorge Oviedo, "A theory of stability in many-to-many matching markets", Theoretical Economics 1(2) (2006), 233–273, Section 6.1, the inclusion in Theorem 6.1(i), and Section 11, Lemma 11.7 and its proof. <http://econtheory.org/ojs/index.php/te/article/viewFile/2006233/614/23>

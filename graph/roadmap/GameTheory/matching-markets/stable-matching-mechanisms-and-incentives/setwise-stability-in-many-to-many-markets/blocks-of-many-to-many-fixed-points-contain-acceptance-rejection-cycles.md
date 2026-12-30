# Blocks of many-to-many fixed points contain acceptance–rejection cycles

In a [finite many-to-many matching market](../../many-to-many-stability/many-to-many-matching/definitions/market.md), an agent $a$ *wants to add* $b$ at a matching $\mu$ if $b \in \mathrm{Ch}(\mu(a) \cup \{b\}, P(a))$. An *acceptance–rejection cycle* for $\mu$ is an alternating sequence $(w_0, f_0, w_1, f_1, \dots, w_K, f_K)$ of workers and firms, with $K \ge 1$ and $(w_0, f_0) = (w_K, f_K)$, such that, for $0 \le k < K$, $w_k$ wants to add $f_k$, $f_k$ does not want to add $w_k$, $f_k$ wants to add $w_{k+1}$, and $w_{k+1}$ does not want to add $f_k$.

If every preference is substitutable, $\mu$ is in the [fix-point set](../../many-to-many-stability/fixed-point-operator-of-many-to-many-matching/fixed-point-set.md) $\mathcal E(P)$, and $\langle W', F', \mu' \rangle$ is a block of $\mu$ in the sense of the core, then there is an acceptance–rejection cycle for $\mu$ whose consecutive pairs are links of $\mu'$ that are not links of $\mu$. In particular this holds for setwise stable matchings when firms are substitutable and workers [strongly substitutable](strongly-substitutable-preferences.md).

## Depends on

- [Coalitional block of a many-to-many matching](../../many-to-many-stability/many-to-many-matching/definitions/block.md)
- [Setwise stability of a many-to-many matching](../../many-to-many-stability/many-to-many-matching/definitions/setwise-stability.md)
- [The fixed-point set of the many-to-many operator](../../many-to-many-stability/fixed-point-operator-of-many-to-many-matching/fixed-point-set.md)
- [Strongly substitutable preferences](strongly-substitutable-preferences.md)

## Proof depends on

- [Fixed points of the many-to-many operator are individually rational matchings](../../many-to-many-stability/fixed-points-of-the-many-to-many-operator-are-individually-rational-matchings.md)
- [With strongly substitutable workers, fixed points are setwise stable](with-strongly-substitutable-workers-fixed-points-are-setwise-stable.md)
- [Strongly substitutable preferences are substitutable](strongly-substitutable-preferences-are-substitutable.md)

*From a worker.* Let $w \in W'$ with $\mu'(w) \mathrel{P(w)} \mu(w)$.

- As $\mu$ is individually rational, $\mathrm{Ch}(\mu(w) \cup \mu'(w), P(w))$ is not inside $\mu(w)$. Pick $f$ in it outside $\mu(w)$. Then $f \in \mu'(w) \setminus \mu(w)$, so $f \in F'$ and $w \in \mu'(f) \setminus \mu(f)$.
- Substitutability gives $f \in \mathrm{Ch}(\mu(w) \cup \{f\}, P(w))$: $w$ wants to add $f$, and $w \in U(f, \mu)$.
- As $\mu(f) \cup \{w\} \subseteq U(f, \mu)$ and $\mu(f) = \mathrm{Ch}(U(f, \mu), P(f))$, $\mathrm{Ch}(\mu(f) \cup \{w\}, P(f)) = \mu(f) \not\ni w$: $f$ does not want to add $w$.
- $\mu'(f) \ne \mu(f)$ and $\mu'(f) \mathrel{R(f)} \mu(f)$, so $\mu'(f) \mathrel{P(f)} \mu(f)$.

*From a firm.* The same argument with the roles exchanged gives $w' \in \mu'(f) \setminus \mu(f)$ with $w' \in W'$, such that $f$ wants to add $w'$, $w'$ does not want to add $f$, and $\mu'(w') \mathrel{P(w')} \mu(w')$.

*The cycle.* A block has a strictly improving member. If it is a firm, start with the second step. Alternating the two steps gives an infinite sequence of workers in the finite set $W'$, so some worker repeats, $w_l = w_k$ with $l < k$. The segment from $w_l$ to $w_k$, closed at $w_k = w_l$, is an acceptance–rejection cycle. Its pairs $(w_j, f_j)$ and $(f_j, w_{j+1})$ are links of $\mu'$ outside $\mu$.

The case of setwise stable matchings follows because they are fixed points.

## Sources

- Federico Echenique and Jorge Oviedo, "A theory of stability in many-to-many matching markets", Theoretical Economics 1(2) (2006), 233–273, Section 8, Definition 8.1, Theorem 8.2 and Corollary 8.3, and Section 13.2, the proof of Theorem 8.2. <http://econtheory.org/ojs/index.php/te/article/viewFile/2006233/614/23>

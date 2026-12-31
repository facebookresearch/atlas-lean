# Firms and workers have opposed interests over many-to-many fixed points

In a [finite many-to-many matching market](../../many-to-many-stability/many-to-many-matching/definitions/market.md) with substitutable firms and [strongly substitutable](../../stable-matching-mechanisms-and-incentives/setwise-stability-in-many-to-many-markets/strongly-substitutable-preferences.md) workers, let $\nu, \nu'$ be in the [fix-point set](../../many-to-many-stability/fixed-point-operator-of-many-to-many-matching/fixed-point-set.md) $\mathcal E(P)$.

1. If every worker weakly prefers $\nu'(w)$ to $\nu(w)$, then every firm weakly prefers $\nu(f)$ to $\nu'(f)$.
2. If moreover firms' preferences are strongly substitutable, and every firm weakly prefers $\nu'(f)$ to $\nu(f)$, then every worker weakly prefers $\nu(w)$ to $\nu'(w)$.

## Depends on

- [The fixed-point set of the many-to-many operator](../../many-to-many-stability/fixed-point-operator-of-many-to-many-matching/fixed-point-set.md)
- [Strongly substitutable preferences](../../stable-matching-mechanisms-and-incentives/setwise-stability-in-many-to-many-markets/strongly-substitutable-preferences.md)

## Proof depends on

- [Fixed points of the many-to-many operator are individually rational matchings](../../many-to-many-stability/fixed-points-of-the-many-to-many-operator-are-individually-rational-matchings.md)
- [Strongly substitutable preferences are substitutable](../../stable-matching-mechanisms-and-incentives/setwise-stability-in-many-to-many-markets/strongly-substitutable-preferences-are-substitutable.md)

*Part 1.* Suppose some firm has $\nu'(f) \mathrel{P(f)} \nu(f)$, and let $C = \mathrm{Ch}(\nu(f) \cup \nu'(f), P(f))$, which is weakly preferred to $\nu'(f)$, hence strictly to $\nu(f)$.

- As $\nu(f)$ is choice-closed, $C \not\subseteq \nu(f)$. Pick $w \in C \setminus \nu(f)$, so $w \in \nu'(f)$.
- Substitutability of $P(f)$ gives $w \in \mathrm{Ch}(\nu(f) \cup \{w\}, P(f))$, so $f \in V(w, \nu)$.
- As both are matchings, $f \in \nu'(w) \setminus \nu(w)$. So $\nu'(w) \ne \nu(w)$ and $\nu'(w) \mathrel{P(w)} \nu(w)$.
- As $\nu'(w)$ is choice-closed and contains $f$, $f \in \mathrm{Ch}(\nu'(w) \cup \{f\}, P(w))$. Strong substitutability gives $f \in \mathrm{Ch}(\nu(w) \cup \{f\}, P(w))$, a set that differs from $\nu(w)$ and is therefore strictly better than it.
- But $\nu(w) \cup \{f\} \subseteq V(w, \nu)$ and $\nu(w) = \mathrm{Ch}(V(w, \nu), P(w))$, a contradiction.

*Part 2.* The workers' preferences are strongly substitutable, hence substitutable. So when the firms' preferences are strongly substitutable too, the hypotheses of part 1 hold with firms and workers exchanged, and the same argument applies.

## Sources

- Federico Echenique and Jorge Oviedo, "A theory of stability in many-to-many matching markets", Theoretical Economics 1(2) (2006), 233–273, Section 9.3, Theorem 9.8, and Section 14.2, its proof. <http://econtheory.org/ojs/index.php/te/article/viewFile/2006233/614/23>

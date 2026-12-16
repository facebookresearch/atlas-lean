# Fixed points of the many-to-many operator are individually rational matchings

In a [many-to-many matching](many-to-many-matching-pairwise-and-setwise-stability.md) market, every pre-matching $\nu$ in the [fix-point set](the-fixed-point-operator-of-many-to-many-matching.md) $\mathcal E(P)$ is a matching, and it is individually rational.

## Depends on

- [The fixed-point operator of many-to-many matching](the-fixed-point-operator-of-many-to-many-matching.md)

## Proof depends on

None beyond the statement prerequisites.

## Proof

Two facts about a choice set: $\mathrm{Ch}(\mathrm{Ch}(S, P), P) = \mathrm{Ch}(S, P)$, and if $\mathrm{Ch}(S, P) \subseteq S' \subseteq S$ then $\mathrm{Ch}(S', P) = \mathrm{Ch}(S, P)$.

*Individual rationality.* For a firm, $\nu(f) = \mathrm{Ch}(U(f, \nu), P(f))$, so $\mathrm{Ch}(\nu(f), P(f)) = \nu(f)$. The same holds for every worker.

*Consistency.* Let $w \in \nu(f)$.

- Then $w \in U(f, \nu)$, so $f \in \mathrm{Ch}(\nu(w) \cup \{f\}, P(w))$.
- As $w \in \nu(f) = \mathrm{Ch}(\nu(f), P(f))$, we have $\mathrm{Ch}(\nu(f) \cup \{w\}, P(f)) = \nu(f) \ni w$, so $f \in V(w, \nu)$.
- Also $\nu(w) = \mathrm{Ch}(V(w, \nu), P(w)) \subseteq V(w, \nu)$. So $\nu(w) \cup \{f\} \subseteq V(w, \nu)$, and $\nu(w)$, the best subset of $V(w, \nu)$, is weakly preferred to $\mathrm{Ch}(\nu(w) \cup \{f\}, P(w))$.
- But $\mathrm{Ch}(\nu(w) \cup \{f\}, P(w))$ is weakly preferred to its subset $\nu(w)$. Preferences are strict, so the two sets are equal, and $f \in \nu(w)$.

The same argument with firms and workers exchanged shows that $f \in \nu(w)$ implies $w \in \nu(f)$.

## Sources

- Federico Echenique and Jorge Oviedo, "A theory of stability in many-to-many matching markets", Theoretical Economics 1(2) (2006), 233–273, Section 11, Lemma 11.4 and its proof. <http://econtheory.org/ojs/index.php/te/article/viewFile/2006233/614/23>

# Strongly pairwise stable many-to-many matchings

In a [many-to-many matching](many-to-many-matching-pairwise-and-setwise-stability.md) market with preferences $P$, a pair $(D, f)$ of a nonempty set $D \subseteq W$ of workers and a firm $f$ *blocks\** a matching $\mu$ if

- $D \cap \mu(f) = \emptyset$;
- $D \subseteq \mathrm{Ch}(\mu(f) \cup D, P(f))$; and
- $f \in \mathrm{Ch}(\mu(w) \cup \{f\}, P(w))$ for every $w \in D$.

So $f$ would hire all of $D$, possibly dropping some of its workers, and each worker of $D$ would add $f$, possibly dropping some firms. A matching $\mu$ is *stable\** if it is individually rational and no pair blocks\* it. Write $S^*(P)$ for the set of stable\* matchings and $S(P)$ for the set of pairwise stable matchings.

## Depends on

- [Many-to-many matching, pairwise and setwise stability](many-to-many-matching-pairwise-and-setwise-stability.md)

## Proof depends on

None: a definition has no proof.

## Sources

- Federico Echenique and Jorge Oviedo, "A theory of stability in many-to-many matching markets", Theoretical Economics 1(2) (2006), 233–273, Section 4.5, Definition 4.7. <http://econtheory.org/ojs/index.php/te/article/viewFile/2006233/614/23>

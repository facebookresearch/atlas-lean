# Fixed points of the many-to-many operator are individually rational matchings

Let a [many-to-many matching](many-to-many-matching-pairwise-and-setwise-stability.md) market have a finite set $W$ of workers and a finite set $F$ of firms, and give each worker $w$ a strict preference $P(w)$ over the subsets of $F$ and each firm $f$ a strict preference $P(f)$ over the subsets of $W$: a strict total order, where $A \mathrel{P(a)} B$ says that agent $a$ prefers the set of partners $A$ to $B$. For a set $S$ of possible partners of $a$, $\mathrm{Ch}(S, P(a))$ is the most preferred subset of $S$.

A pre-matching $\nu$ assigns to each firm $f$ a set $\nu(f) \subseteq W$ and to each worker $w$ a set $\nu(w) \subseteq F$, with no consistency required between them. The [operator](the-fixed-point-operator-of-many-to-many-matching.md) $T$ sends $\nu$ to the pre-matching with $(T\nu)(f) = \mathrm{Ch}(U(f, \nu), P(f))$ and $(T\nu)(w) = \mathrm{Ch}(V(w, \nu), P(w))$, where $U(f, \nu)$ is the set of workers $w$ with $f \in \mathrm{Ch}(\nu(w) \cup \{f\}, P(w))$ and $V(w, \nu)$ is the set of firms $f$ with $w \in \mathrm{Ch}(\nu(f) \cup \{w\}, P(f))$. The fix-point set $\mathcal E(P)$ is the set of pre-matchings $\nu$ with $T\nu = \nu$. A matching is a pre-matching with $f \in \nu(w)$ if and only if $w \in \nu(f)$; it is individually rational when every agent $a$ keeps all its partners, $\nu(a) = \mathrm{Ch}(\nu(a), P(a))$.

Then every pre-matching $\nu$ in $\mathcal E(P)$ is a matching, and it is individually rational.

## Sources

- Federico Echenique and Jorge Oviedo, "A theory of stability in many-to-many matching markets", Theoretical Economics 1(2) (2006), 233–273, Section 11, Lemma 11.4 and its proof. <http://econtheory.org/ojs/index.php/te/article/viewFile/2006233/614/23>

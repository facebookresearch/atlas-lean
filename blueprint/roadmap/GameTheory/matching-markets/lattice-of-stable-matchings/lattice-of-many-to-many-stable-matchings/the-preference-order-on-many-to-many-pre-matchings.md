# The preference order on many-to-many pre-matchings

In a [many-to-many matching](../../many-to-many-stability/many-to-many-matching-pairwise-and-setwise-stability.md) market, for [pre-matchings](../../many-to-many-stability/the-fixed-point-operator-of-many-to-many-matching.md) $\nu, \nu'$ put $\nu' \le \nu$ if every firm has $\nu(f) \mathrel{R(f)} \nu'(f)$ and every worker has $\nu'(w) \mathrel{R(w)} \nu(w)$. Moving up makes every firm weakly better off and every worker weakly worse off, now in the agents' own preferences.

Each $R(a)$ is a complete strict order on subsets, so $\le$ is the product of chains, ordered componentwise, with the workers' chains reversed. Any two pre-matchings have the join $\nu \vee \nu'$, which gives each firm the better of $\nu(f), \nu'(f)$ and each worker the worse of $\nu(w), \nu'(w)$, and the meet $\nu \wedge \nu'$, which gives the reverse. A pre-matching is *acceptable* if every agent weakly prefers its set to $\emptyset$.

## Depends on

- [The fixed-point operator of many-to-many matching](../../many-to-many-stability/the-fixed-point-operator-of-many-to-many-matching.md)

## Proof depends on

None: a definition has no proof.

## Sources

- Federico Echenique and Jorge Oviedo, "A theory of stability in many-to-many matching markets", Theoretical Economics 1(2) (2006), 233–273, Section 9.2, Definition 9.3 and Remark 9.5. <http://econtheory.org/ojs/index.php/te/article/viewFile/2006233/614/23>

# The preference order on many-to-many pre-matchings

In a [finite many-to-many matching market](../../many-to-many-stability/many-to-many-matching/definitions/market.md), for [pre-matchings](../../many-to-many-stability/fixed-point-operator-of-many-to-many-matching/pre-matching.md) $\nu, \nu'$ put $\nu' \le \nu$ if every firm has $\nu(f) \mathrel{R(f)} \nu'(f)$ and every worker has $\nu'(w) \mathrel{R(w)} \nu(w)$. Moving up makes every firm weakly better off and every worker weakly worse off, now in the agents' own preferences.

For each agent $a$, $R(a)$ is the total order obtained by adjoining equality to the strict preference $P(a)$ over sets. Thus $A \mathrel{R(a)} D$ if and only if $A = D$ or $A \mathrel{P(a)} D$. A pre-matching is *acceptable* if every agent weakly prefers its assigned set to $\emptyset$.

## Remarks

The source's claims beyond the statement above. Echenique and Oviedo note that this order makes the pre-matchings a lattice: the join $\nu \vee \nu'$ gives each firm the better of $\nu(f), \nu'(f)$ and each worker the worse of $\nu(w), \nu'(w)$, and the meet $\nu \wedge \nu'$ gives each firm the worse and each worker the better (Remark 9.5, p. 251).

## Depends on

- [Many-to-many matching market](../../many-to-many-stability/many-to-many-matching/definitions/market.md)
- [Many-to-many pre-matchings](../../many-to-many-stability/fixed-point-operator-of-many-to-many-matching/pre-matching.md)

## Proof depends on

None: a definition has no proof.

## Sources

- Federico Echenique and Jorge Oviedo, "A theory of stability in many-to-many matching markets", Theoretical Economics 1(2) (2006), 233–273, Section 3 (p. 239, weak versions of preference relations), Section 9.2, Definition 9.3 and Remark 9.5 (p. 251) (not read; unverified).

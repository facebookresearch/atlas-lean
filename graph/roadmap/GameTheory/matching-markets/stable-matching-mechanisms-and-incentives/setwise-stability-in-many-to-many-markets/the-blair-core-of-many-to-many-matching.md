# The Blair core of many-to-many matching

In a [finite many-to-many matching market](../../many-to-many-stability/many-to-many-matching/definitions/market.md), the *Blair core* $C(P^B)$ is the core defined with [Blair's relations](../../lattice-of-stable-matchings/lattice-of-many-to-many-stable-matchings/blairs-order-on-many-to-many-pre-matchings.md) $\succeq^B_s$ in place of the agents' preferences. A *Blair block* of a matching $\mu$ is a triple $\langle W', F', \hat\mu \rangle$ with $W' \cup F' \ne \emptyset$ and $\hat\mu$ a matching such that every $s \in W' \cup F'$ has $\hat\mu(s) \subseteq W' \cup F'$ and $\hat\mu(s) \succeq^B_s \mu(s)$, with $\hat\mu(s) \succ^B_s \mu(s)$ for some $s \in W' \cup F'$. The Blair core is the set of matchings with no Blair block.

## Depends on

- [Core of a many-to-many matching market](../../many-to-many-stability/many-to-many-matching/definitions/core.md)
- [Blair's order on many-to-many pre-matchings](../../lattice-of-stable-matchings/lattice-of-many-to-many-stable-matchings/blairs-order-on-many-to-many-pre-matchings.md)

## Proof depends on

None: a definition has no proof.

## Sources

- Federico Echenique and Jorge Oviedo, "A theory of stability in many-to-many matching markets", Theoretical Economics 1(2) (2006), 233–273, Section 4.4, the Blair core. <http://econtheory.org/ojs/index.php/te/article/viewFile/2006233/614/23>

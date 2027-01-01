# The individually rational core and the bargaining set of many-to-many matching

In a [finite many-to-many matching market](../../many-to-many-stability/many-to-many-matching/definitions/market.md) with preferences $P$, let $\mu$ be a matching.

- A block $\langle W', F', \mu' \rangle$ of $\mu$ is *individually rational* if $\mu'(s) = \mathrm{Ch}(\mu'(s), P(s))$ for every $s \in W' \cup F'$. The *individually rational core* $\mathrm{IRC}(P)$ is the set of individually rational matchings with no individually rational block.
- An *objection* to $\mu$ is a triple $\langle W', F', \mu' \rangle$ with $W' \cup F' \ne \emptyset$ and $\mu'$ a matching such that every $s \in W' \cup F'$ has $\mu'(s) \setminus \mu(s) \subseteq W' \cup F'$ and $\mu'(s) \mathrel{P(s)} \mu(s)$. That is, it satisfies the conditions of a setwise block except individual rationality.
- A *counterobjection* to an objection $\langle W', F', \mu' \rangle$ is an objection $\langle W'', F'', \mu'' \rangle$ to $\mu'$ with $W'' \subseteq W'$ and $F'' \subseteq F'$. The *bargaining set* $\mathcal B(P)$ is the set of individually rational matchings every objection to which has a counterobjection.

Write $\mathrm{SW}(P)$ for the set of setwise stable matchings.

## Depends on

- [Individual rationality of a many-to-many matching](../../many-to-many-stability/many-to-many-matching/definitions/individual-rationality.md)
- [Coalitional block of a many-to-many matching](../../many-to-many-stability/many-to-many-matching/definitions/block.md)
- [Setwise block of a many-to-many matching](../../many-to-many-stability/many-to-many-matching/definitions/setwise-block.md)
- [Setwise stability of a many-to-many matching](../../many-to-many-stability/many-to-many-matching/definitions/setwise-stability.md)

## Proof depends on

None: a definition has no proof.

## Sources

- Federico Echenique and Jorge Oviedo, "A theory of stability in many-to-many matching markets", Theoretical Economics 1(2) (2006), 233–273, Sections 4.2–4.3, Definitions 4.3–4.6. <http://econtheory.org/ojs/index.php/te/article/viewFile/2006233/614/23>

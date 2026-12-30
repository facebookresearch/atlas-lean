# The fixed-point operator of many-to-many matching

In a [finite many-to-many matching market](many-to-many-matching/definitions/market.md) with workers $W$, firms $F$ and preferences $P$, a *pre-matching* is a pair $\nu = (\nu_F, \nu_W)$ of maps $\nu_F : F \to 2^W$ and $\nu_W : W \to 2^F$, with no consistency required between them. Write $\nu(f) = \nu_F(f)$ and $\nu(w) = \nu_W(w)$. A pre-matching is a matching exactly when $f \in \nu(w)$ if and only if $w \in \nu(f)$.

For a pre-matching $\nu$, a firm $f$ and a worker $w$, let

$$U(f, \nu) = \{w \in W : f \in \mathrm{Ch}(\nu(w) \cup \{f\}, P(w))\}, \qquad V(w, \nu) = \{f \in F : w \in \mathrm{Ch}(\nu(f) \cup \{w\}, P(f))\}.$$

So $U(f, \nu)$ is the set of workers who would add $f$ to their firms, possibly dropping others, and $V(w, \nu)$ the set of firms that would hire $w$. The map $T$ on pre-matchings is

$$(T\nu)(f) = \mathrm{Ch}(U(f, \nu), P(f)), \qquad (T\nu)(w) = \mathrm{Ch}(V(w, \nu), P(w)).$$

The *fix-point set* is $\mathcal E(P) = \{\nu : T\nu = \nu\}$.

The *$T$-algorithm* iterates $T$ from a pre-matching $\nu$; it *stops at* $\nu'$ if $T^k \nu = \nu'$ for all large $k$, and then $\nu' \in \mathcal E(P)$. The two starting points used are $\nu_0$, with $\nu_0(f) = \emptyset$ and $\nu_0(w) = F$, and $\nu_1$, with $\nu_1(f) = W$ and $\nu_1(w) = \emptyset$.

## Depends on

- [Many-to-many matching market](many-to-many-matching/definitions/market.md)
- [Many-to-many matching](many-to-many-matching/definitions/matching.md)
- [Choice of a partner set](many-to-many-matching/definitions/choice.md)

## Proof depends on

None: a definition has no proof.

## Related topics

- [Pre-matchings and Adachi's operator](../../../GraphTheory/matchings-and-flows/stable-matching-structure-and-polytopes/adachi-pre-matching-operator.md): the one-to-one version.

## Sources

- Federico Echenique and Jorge Oviedo, "A theory of stability in many-to-many matching markets", Theoretical Economics 1(2) (2006), 233–273, Sections 5.1–5.2 and Definition 5.1. <http://econtheory.org/ojs/index.php/te/article/viewFile/2006233/614/23>

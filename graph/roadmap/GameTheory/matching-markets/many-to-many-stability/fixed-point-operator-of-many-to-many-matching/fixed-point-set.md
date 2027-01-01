# The fixed-point set of the many-to-many operator

Consider a [finite many-to-many market](../many-to-many-matching/definitions/market.md) with preferences $P$ and decidable equality on each side. Either side may be empty. Write $T$ for the [operator](operator.md) that updates each agent's partners by choosing from the willing partners. Its *fixed-point set* consists of the [pre-matchings](pre-matching.md) unchanged by this update:

$$
\mathcal E(P)=\{\nu : T\nu=\nu\}.
$$

## Sources

- Federico Echenique and Jorge Oviedo, "A theory of stability in many-to-many matching markets", Theoretical Economics 1(2) (2006), 233–273, Sections 5.1–5.2 and Definition 5.1.

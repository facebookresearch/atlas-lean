# Transport from the native KL formula to the canonical divergence

Let $Z$ be a
nonempty finite set with a measurable space in which singletons are measurable, and let
$Q$ and $R$ be probability mass functions on $Z$ with $Q(z) \ne 0$ and $R(z) \ne 0$ for
every $z \in Z$. Write $q(z)$ and $r(z)$ for their real masses. Then the canonical
divergence equals the native formula:
$\mathrm{KL}(Q \parallel R) = \mathrm{ofReal}(\sum_z q(z)(\log q(z) - \log r(z)))$,
in nats, hence finite. This reuses `InformationTheory.toReal_klDiv_toMeasure`.

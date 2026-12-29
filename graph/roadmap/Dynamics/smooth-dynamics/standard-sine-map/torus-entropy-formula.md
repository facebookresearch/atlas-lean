# Pesin’s entropy formula for smooth area-preserving torus maps

Let $F$ be a $C^\infty$ diffeomorphism of the flat torus
$\mathbb T^2=(\mathbb R/\mathbb Z)^2$ preserving normalized area $m$.
Let $\lambda_+(z)$ be the [larger Lyapunov exponent](torus-top-exponent.md)
at $z$, defined $m$-almost everywhere. Then the Kolmogorov–Sinai entropy of
$F$ for $m$ satisfies

$$
h_m(F)=\int_{\mathbb T^2}\lambda_+(z)\,dm(z).
$$

Both the exponent and the entropy use natural logarithms. The equality is
in $[0,\infty]$, with the finite integral viewed in that interval. Here
$h_m(F)$ is the supremum over finite measurable partitions modulo null sets
of the limsup of the block entropy divided by the block length. Neither
ergodicity nor nonvanishing of the exponents is required.

## Depends on

- [Toral dynamical system](../../ergodic-theory/lax-approximation-theorem/toral-dynamical-system.md)
- [The top Lyapunov exponent for torus area](torus-top-exponent.md)
- [Kolmogorov–Sinai entropy](../../ergodic-theory/kolmogorov-sinai-entropy/ks-entropy.md)

## Proof depends on

- [The Lyapunov pair for a smooth area-preserving torus map](torus-lyapunov-pair.md)

## Related results

- [Pesin entropy formula (planar case)](../entropy-dimension-and-lyapunov-exponents/pesin-formula.md) concerns a diffeomorphism of the plane with an ergodic probability and additional dimension and exponent hypotheses. It does not supply the torus formula.

## Sources

- ATLAS, *Pesin’s entropy formula for smooth area-preserving torus maps*, revision `ef71538492ad303b6c7319de238b025a49db8e66`, lines 3–7 (torus statement).
- Ya. B. Pesin, [*Characteristic Lyapunov exponents and smooth ergodic theory*](https://doi.org/10.1070/RM1977v032n04ABEH001639), Russian Math. Surveys 32 (1977), no. 4, pp. 55–114 (not read; unverified).
- Application to the standard map: OpenAI, *Positive Metric Entropy for the Standard Map at Large Parameters*, preprint dated 23 September 2026, introduction (not read; unverified).

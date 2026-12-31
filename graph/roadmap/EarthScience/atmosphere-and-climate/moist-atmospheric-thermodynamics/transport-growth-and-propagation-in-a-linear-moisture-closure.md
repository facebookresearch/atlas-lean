# Transport growth and propagation in a linear moisture closure

Consider a uniform atmosphere at rest on a periodic horizontal interval of
length $L>0$. In a weak temperature gradient approximation hold the dry
static energy fixed and let $q(x,t)$ be the departure of column moisture
energy from its reference value. Here $x$ is horizontal position and $t$
is time. Prescribe a heating perturbation $Q'=a q$ and a signed circulation
perturbation $m'=bQ'$, with primes denoting departures, not derivatives.
The heating enters through this circulation response.

Take the perturbation of outward energy export to be $\Gamma m'$.
The real coefficient $\Gamma$ is a prescribed incremental response, not
the ratio of export to mass flux at rest. With other local tendency
$-\lambda q$, transport speed $c$ and diffusivity $\kappa$, assume

$$
\partial_t q+c\,\partial_x q
=-\Gamma ab\,q-\lambda q+\kappa\,\partial_x^2 q,
\qquad q(x+L,t)=q(x,t).
$$

All coefficients are constant and real, with $\kappa\ge0$. For any integer
$j$, put $k=2\pi j/L$. A complex mode
$A\exp((\sigma-i\omega)t+ikx)$ with $A>0$, $i^2=-1$, real growth rate
$\sigma$ and signed angular frequency $\omega\in\mathbb R$ solves this
equation if and only if

$$
\sigma=-\Gamma ab-\lambda-\kappa k^2,
\qquad \omega=ck.
$$

Thus the amplitude grows exactly when $-\Gamma ab>\lambda+\kappa k^2$,
is constant at equality and decays below the threshold. If $ab>0$ and
$\lambda\ge0$, growth requires negative $\Gamma$, but its sign alone
does not guarantee growth. Changing $c$ leaves $\sigma$ unchanged.

For $j\ne0$ the real part has phase speed $c$ and spatial variance
$A^2\exp(2\sigma t)/2$, using the mean over one period. For $j=0$ the
mode is spatially constant, with zero variance and no phase speed.

## Depends on

- [Moist static energy and dry static energy](moist-static-energy-conservation.md)
- [Weak temperature gradient balance for dry static energy](weak-temperature-gradient-balance.md)
- [Export normalization and the advective variance contribution](export-normalization-and-the-advective-variance-contribution.md), for the outward sign and the distinction from a zero-flow ratio.
- [A derivative vector at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivatives-of-functions-of-one-variable/a-derivative-vector-at-a-point.md)

## Proof depends on

- [Derivative of the complex exponential](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [Chain rule in one variable](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)
- [Modulus of the complex exponential](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/modulus-of-the-complex-exponential.md)
- [Periodicity of the complex exponential](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/fibres-of-the-complex-exponential.md)
- [Complex cosine](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-cosine.md)
- [Integral of a derivative on an ordered interval](../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)

## Expansion

This comparison model prescribes propagation independently of the heating
feedback. A comparison with the Madden–Julian oscillation would require
wave dynamics that relate heating to horizontal winds and convergence and
determine a propagation speed. It would also require a moisture–heating
feedback that determines the phase of the heating relative to moisture
and circulation, and hence its effect on growth. A sign diagnosed in
nonrotating self-aggregation does not identify a propagating Madden–Julian
mode.

## Remarks

The source's claims beyond the statement above. Beucler, Cronin and Emanuel
leave gross moist stability undefined in their motionless reference state.
For a disturbed column they discuss the possibility of growth of a moist
static energy perturbation under negative gross moist stability. See §2.2,
p. 1928, after (9) (not read; unverified).

## Sources

- The closure and its mode calculation are derived here for comparison.
- T. Beucler, T. Cronin and K. Emanuel,
  [*A Linear Response Framework for Radiative-Convective Instability*](https://texmex.mit.edu/pub/emanuel/PAPERS/Beucler_et_al_2018.pdf),
  Journal of Advances in Modeling Earth Systems 10 (2018), §§2.1–2.2,
  pp. 1926–1928, (2)–(9) and the discussion after (9) (not read; unverified),
  for the moisture response and limits of the stability argument.
- A. A. Wing, K. Emanuel, C. E. Holloway and C. Muller,
  [*Convective Self-Aggregation in Numerical Simulations: A Review*](https://texmex.mit.edu/pub/emanuel/PAPERS/Wing_etal_2017.pdf),
  Surveys in Geophysics (2017), §5.4, PDF pp. 21–22 (not read; unverified),
  for possible connections to Madden–Julian dynamics.
- A. H. Sobel, J. Nilsson and L. M. Polvani, *The Weak Temperature Gradient
  Approximation and Balanced Tropical Moisture Waves*, Journal of the
  Atmospheric Sciences 58 (2001), pp. 3650–3665 (not read; unverified),
  for background.

# Irrationality of the Erdős–Borwein constant

The reciprocal sum of the set $\{2^n-1:n\ge1\}$ converges to an irrational
real number:

$$
\sum_{n=1}^{\infty}\frac1{2^n-1}\notin\mathbb Q.
$$

This is the Erdős–Borwein constant. The denominators are all positive
Mersenne numbers, not just Mersenne primes. The exponent $n=0$ is excluded.
The denominators are strictly increasing, so the sequence sum is also a
set sum without repetitions. The assertion is irrationality, not
transcendence.

## Depends on

The denominator set is defined above.

## Proof depends on

The Lambert-series irrationality ingredients are specified under Expansion.

## Expansion

Separate convergence by geometric comparison from irrationality. Follow
Erdős' Lambert-series proof, or specialize Borwein's theorem on
$\sum_{n\ge1}1/(q^n+r)$ to $q=2$, $r=-1$. Here
$r=-1\ne-2^n$ for every $n\ge1$, as Borwein's denominator hypothesis
requires. For the latter route, state
and link the rational-approximation and denominator estimates with the
nonzero-denominator hypotheses before creating the final proof task.

## Sources

- Paul Erdős, *On arithmetical properties of Lambert series*, Journal of
  the Indian Mathematical Society (N.S.) 12 (1948), 63–66.
- Peter B. Borwein, *On the irrationality of certain series*, Mathematical
  Proceedings of the Cambridge Philosophical Society 112 (1992), 141–146,
  abstract and the references to the Lambert-series theorem:
  <https://doi.org/10.1017/S030500410007081X>.

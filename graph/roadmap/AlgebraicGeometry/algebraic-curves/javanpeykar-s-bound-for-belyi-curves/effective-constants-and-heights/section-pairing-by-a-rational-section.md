# Normalized Arakelov pairing from a rational section

Let $K$ be a number field, $S=\operatorname{Spec}\mathcal O_K$ and
$\mathcal X$ a regular arithmetic surface over $S$ of generic genus at least one.
Let $P:S\to\mathcal X$ be a section and $\overline L$ an admissible Hermitian
line bundle on $\mathcal X$. In the Arakelov pairing, give the divisor $P(S)$
zero coefficients at infinity.

Choose a nonzero rational section $s$ of $L$ whose divisor
$D=\operatorname{div}_{\mathcal X}(s)$ does not contain $P(S)$ in its support.
For each embedding $\sigma:K\hookrightarrow\mathbb C$, write $P_\sigma$ for
the point on the complex fibre. Then

$$
\frac{(P,\overline L)_{\mathrm{Ar}}}{[K:\mathbb Q]}
=\frac{(P,D)_{\mathrm{fin}}}{[K:\mathbb Q]}
-\frac{1}{[K:\mathbb Q]}\sum_{\sigma:K\hookrightarrow\mathbb C}
\log\lVert s(P_\sigma)\rVert_\sigma.
$$

Here the finite intersection counts local intersection lengths with their
divisor multiplicities and logarithmic residue field sizes. The sum uses
norms, not squared norms, and counts both embeddings of each nonreal pair.

## Depends on

- [Regular arithmetic surface](../../../arithmetic-geometry/arakelov-surfaces-and-bogomolov/arakelov-surfaces-and-pairing/regular-arithmetic-surface.md)
- [Admissible Hermitian line bundles and Arakelov divisors](../../../arithmetic-geometry/arakelov-surfaces-and-bogomolov/arakelov-surfaces-and-pairing/admissible-hermitian-line-bundle-on-arithmetic-surface.md)
- [Arakelov intersection pairing](../../../arithmetic-geometry/arakelov-surfaces-and-bogomolov/arakelov-surfaces-and-pairing/arakelov-intersection-pairing.md)

## Proof depends on

- [Arakelov metrics](../../arakelov-invariants-of-curves/arakelov-green-function-proof/arakelov-metrics.md), for the norm of the canonical section of a point divisor.
- [Invariance of the Arakelov pairing under linear equivalence](../../../arithmetic-geometry/arakelov-surfaces-and-bogomolov/arakelov-surfaces-and-pairing/invariance-of-arakelov-pairing-under-linear-equivalence.md), to compute with the divisor representing the metrized bundle.

## Expansion

Express the metric in the trivialization given by $s$ using the Green
function of $D$ and a constant at each embedding. Track that constant
in the intersection with the degree-one divisor $P_\sigma$.

## Sources

The formula is derived here from the Arakelov pairing and the metric on a divisor line bundle.

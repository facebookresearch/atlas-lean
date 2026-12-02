# Bounded perturbations of semigroup generators

Let $X$ be a real or complex Banach space, and let $T(t)$ be a $C_0$ semigroup with generator
$A$, $\|T(t)\|\le M e^{\omega t}$ for $M\ge1$ and real $\omega$. For every bounded linear
operator $B:X\to X$, the operator $A+B$ on the same domain $D(A)$ generates a unique
$C_0$ semigroup $S(t)$ satisfying

$$\|S(t)\|\le M e^{(\omega+M\|B\|)t},\qquad
 S(t)x=T(t)x+\int_0^tT(t-s)B S(s)x\,ds.$$

The integral is a Bochner integral in $X$ for each vector $x$. No commutation of $A$ and $B$
or operator-norm continuity of $T$ is assumed.
Writing $S_0(t)=T(t)$ and
$S_{n+1}(t)x=\int_0^tT(t-s)B S_n(s)x\,ds$, one has

$$S(t)=\sum_{n\ge0}S_n(t),\qquad
 \|S_n(t)\|\le M^{n+1}\|B\|^n e^{\omega t}\frac{t^n}{n!}.$$

The series converges in operator norm uniformly on every bounded time interval.

## Idea

Iterating the variation-of-constants equation inserts the bounded perturbation successively.
The time-simplex factor $t^n/n!$ controls the series and its original-norm growth estimate.

## Depends on

- [Hille–Yosida generation with an exponential growth bound](../hille-yosida/main.md)

## Proof depends on

- [Integral identities for semigroup generators](../../integral-identities-for-semigroup-generators.md)

## Expansion

Separate strong integrability, the Dyson–Phillips terms and estimates, uniform convergence,
the semigroup law, the generator-domain equality, and uniqueness. Include $B=0$ and prove
operator bounds from vector-valued integrals without assuming operator-norm continuity of
$t\mapsto T(t)$.

## Sources

- Klaus-Jochen Engel and Rainer Nagel, *One-Parameter Semigroups for Linear Evolution Equations*.
- Tosio Kato, *Perturbation Theory for Linear Operators*.

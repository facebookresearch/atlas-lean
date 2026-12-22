# First-order conversion in equal stirred tanks in series

Let $n\ge 1$ be an integer. Connect $n$ identical ideal stirred tanks in series, with no bypass or side streams. At steady constant volumetric flow, let their total residence time be $\tau>0$. With constant density, positive inlet concentration, and the same irreversible first-order rate constant $k\ge0$ throughout, the fraction converted at the final outlet is

$$
X_n=1-\left(1+\frac{k\tau}{n}\right)^{-n}.
$$

There are two ways to get this number. Each tank has residence time $\tau/n$, so its steady balance divides its inlet concentration by $1+k\tau/n$. Alternatively, the exit age is gamma distributed with shape $n$ and rate $b=n/\tau$. Averaging $e^{-kt}$ under that law gives $(b/(b+k))^n$, the same unconverted fraction. This agreement ties a tracer measurement to a material balance without equating residence time with its mean.

For $k\tau=1$, one tank converts $1/2$ and two equal tanks convert $5/9$. At fixed total $\tau$, the limit as $n\to\infty$ is the plug-flow value $1-e^{-k\tau}$; at $k=0$ every conversion is zero.

## Depends on

- [First-order conversion in an ideal stirred tank and in plug flow](../plug-flow-reactor/first-order-conversion-of-plug-flow-versus-stirred-tank.md)

## Proof depends on

- [First-order conversion in an ideal stirred tank and in plug flow](../plug-flow-reactor/first-order-conversion-of-plug-flow-versus-stirred-tank.md), for one stage.
- [Age law of equal tanks in series](tanks-in-series-residence-time-distribution-is-gamma.md) and [conversion from an exit-age distribution](conversion-from-exit-age.md), for the second derivation.
- [Gamma integrals](../../../Probability/distributions/continuous/gamma-and-chi-square-laws/gamma-distribution/gamma-moments/integral-pow-mul-exp-neg-mul-gamma-measu.md), at moment order zero.
- [Compound-interest limit for the exponential](../../../Analysis/operator-algebras/banach-algebras-and-functional-calculus/exponential-limits-and-the-lie-trotter-formula/tendsto-one-add-inv-smul-pow.md), in the real numbers with exponent $n$ and fixed $k\tau$, for the plug-flow limit.

## Sources

- H. S. Fogler, *Elements of Chemical Reaction Engineering*, 5th ed., [Chapter 18, Models for Nonideal Reactors](https://websites.umich.edu/~elements/5e/18chap/Fogler_Web_Ch18.pdf), §§18.2.1–18.2.3: the age density, conversion by stage balances, and the segregation-model calculation (18-12).

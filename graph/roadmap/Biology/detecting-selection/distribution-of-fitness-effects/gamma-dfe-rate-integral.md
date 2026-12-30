# Scaled integral for the gamma-DFE substitution rate

Fix a mutation rate $u>0$ and a [gamma distribution of fitness effects](gamma-dfe.md):
$s=-X$, where $X$ has shape $a>0$ and rate $r>0$. At effective population size $N>0$,
let $k_N/u$ be the mean of $F(4Ns)$ in the [deleterious rate model](nearly-neutral-theory-substitution-rate-decrease.md),
with $F(0)=1$ and $F(-y)=y/(e^y-1)$ for $y>0$.

In the variable $y=4NX$, put $q=r/(4N)$. Then, with $\Gamma$ denoting Euler's gamma function,

$$
\frac{k_N}{u}=\frac{q^a}{\Gamma(a)}\int_0^\infty \frac{y^a e^{-qy}}{e^y-1}\,dy.
$$

## Depends on

- [Gamma distribution of fitness effects](gamma-dfe.md)
- [F-based deleterious rate model](nearly-neutral-theory-substitution-rate-decrease.md)
- [Real powers](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)
- [Integration against a measure](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [The gamma DFE is a probability measure](is-probability-measure-gamma-dfe.md)
- [The gamma DFE gives no mass to positive effects](gamma-dfe-ioi-zero.md)
- [Rescaling a gamma DFE divides its rate](gamma-dfe-map-const-mul.md): the scale factor is $4N$.
- [Integration against the gamma density](../../../Probability/distributions/continuous/gamma-and-chi-square-laws/gamma-distribution/integral-gamma-measure-eq-set-integral-i.md): integrate $F(-y)$ at rate $q$.

## Sources

- J. J. Welch, A. Eyre-Walker and D. Waxman, [*Divergence and Polymorphism Under the Nearly Neutral Theory of Molecular Evolution*](https://www.dwaxman.com/Papers/NN.pdf#page=2), Journal of Molecular Evolution 67 (2008), pp. 419–420, (4), (6), (9), (14) and (15). Their $N_e=N$, $\beta=a$, $|\bar\gamma|=4Na/r$, and $d_2/(\mu t)=k_N/u$.

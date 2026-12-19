# The Hurwitz zeta factor in the gamma-DFE substitution rate

Let $u,a,r,N$ be positive real numbers. In the [F-based model](nearly-neutral-theory-substitution-rate-decrease.md),
$k_N/u$ is the mean of $F(4Ns)$ for a selection coefficient $s$ drawn from the
[gamma DFE](gamma-dfe.md) of shape $a$ and rate $r$. Here $F(0)=1$ and $F(-y)=y/(e^y-1)$
for $y>0$. Put $q=r/(4N)$.
The exact rate in this model has the factorization

$$
\frac{k_N}{u}=a q^a\,\zeta(1+a,1+q),\qquad
\zeta(1+a,1+q)=\sum_{m=1}^{\infty}\frac{1}{(m+q)^{1+a}},
$$

where $\zeta(\cdot,\cdot)$ denotes the Hurwitz zeta function.

## Depends on

- [Gamma distribution of fitness effects](gamma-dfe.md)
- [F-based deleterious rate model](nearly-neutral-theory-substitution-rate-decrease.md)
- [Real powers](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)

## Proof depends on

- [Scaled integral for the gamma-DFE substitution rate](gamma-dfe-rate-integral.md)
- [Bose–Einstein integral with an exponential weight](../../../NumberTheory/zeta-l-functions/riemann-zeta/bose-einstein-integral.md): the weight is $e^{-qy}$.
- [Gamma recurrence](../../../Analysis/special-functions/gamma-function/gamma-function-recurrence.md) at the positive real argument $a$.
- [Nonvanishing of the gamma function away from its poles](../../../Analysis/special-functions/gamma-function/gamma-function-no-zeros.md) for the denominator $\Gamma(a)$.

## Sources

- J. J. Welch, A. Eyre-Walker and D. Waxman, [*Divergence and Polymorphism Under the Nearly Neutral Theory of Molecular Evolution*](https://www.dwaxman.com/Papers/NN.pdf#page=3), Journal of Molecular Evolution 67 (2008), p. 420, (14)–(18). Their $\beta=a$, $\beta/|\bar\gamma|=q$ and $d_2/(\mu t)=k_N/u$.

# Expected total substitutional load and load for one gene substitution

Let $s$ and $h$ be real numbers, $N_e > 0$ and $S = N_e s$. Let the frequency $X_t$ of an allele $A_1$ follow the diffusion on $[0, 1]$, absorbed at $0$ and $1$ at the absorption time $\tau$, with time measured in generations, mean change $M(x) = sx(1 - x)\bigl(h + (1 - 2h)x\bigr)$ and variance of change $V(x) = x(1 - x)/(2N_e)$ per generation, and let $\phi(p, x; t)$ be the probability density on the open interval $(0, 1)$ of $X_t$ given $X_0 = p$. For $0 \le p \le 1$ the expected total substitutional load is

$$F(p) = \int_0^\infty \Bigl[\int_0^1 \ell(x)\, \phi(p, x; t)\, dx\Bigr] dt,$$

with the [substitutional load](substitutional-load-with-dominance.md) $\ell$ and the inner integral over $0 < x < 1$; it is the expected value of $\int_0^\tau \ell(X_t)\, dt$, the load summed over the generations until $A_1$ is fixed or lost. For $0 < p \le 1$ the load for one gene substitution is

$$L(p) = \frac{F(p)}{u(p)}, \qquad u(p) = \frac{\int_0^p G(x)\, dx}{\int_0^1 G(x)\, dx}, \qquad G(x) = e^{-2S(2hx + (1 - 2h)x^2)},$$

where $u(p)$ is the probability that $A_1$ is eventually fixed, the [scale-function ratio with dominance](../../selection-duality-and-general-one-dimensional-di/fixation-prob-dominance.md) with $c = S$. Since $u(p) > 0$ for $p > 0$, $L(p)$ is defined there; from $p = 0$ or $p = 1$ the frequency is already absorbed, so $F(0) = F(1) = 0$ and $L(1) = 0$.

## Remarks

The source's claims beyond the statement above. $F(p)$ is also the expected total amount of selective elimination from time $0$ on, and the total load is divided by $u(p)$ because $A_1$ is fixed only with probability $u(p)$; Kimura and Maruyama attribute this definition of $L$ to Maruyama (1967) (§2, p. 103). For a haploid population they use the same definitions with $\ell(x) = s(1 - x)$, $M(x) = sx(1 - x)$ and $V(x) = x(1 - x)/N_e$ (§2, (2.3)–(2.5), pp. 102–103). Kimura and Crow (1969, §5, p. 137) explain the excess of $L$ over the deterministic value by the advantageous mutants that are lost, whose load is spent without producing a substitution.

Other pages state related results: the node [Mutation and substitution loads as path functionals](mutation-and-substitution-loads-as-functionals.md) treats the same total for a general fitness deficit, whose case for an advantageous allele is the [substitutional load](substitutional-load-with-dominance.md), and plans the part of it carried by origins that fix, whereas $L(p)$ divides the total over all origins by $u(p)$.

Measured in units of $2N_e$ generations, $M$ and $V$ become the [drift with dominance](../../selection-duality-and-general-one-dimensional-di/dominance-drift.md) with $c = S$ and the variance $x(1 - x)$, which define a [regular diffusion](../../selection-duality-and-general-one-dimensional-di/is-regular-diffusion-dominance.md).

## Depends on

- [Substitutional load at one locus with dominance](substitutional-load-with-dominance.md)
- [Scale-function ratio with dominance](../../selection-duality-and-general-one-dimensional-di/fixation-prob-dominance.md)

## Proof depends on

None.

## Sources

- M. Kimura and T. Maruyama, The substitutional load in a finite population, *Heredity* 24 (1969), 101–114, <https://doi.org/10.1038/hdy.1969.10>: §3, the definitions of $M$, $V$ and $\phi$ before (3.1), the definition of $F$ after (3.3), (3.6), (3.9) and (3.10), pp. 106–107; for the haploid case §2, (2.4) and (2.5), pp. 102–103.
- T. Maruyama, An application of Kimura's formulae to define the evolutionary load in a small population, *Annual Report of the National Institute of Genetics, Japan* 17 (1967), 72–73 (not read; unverified).
- M. Kimura and J. F. Crow, Natural selection and gene substitution, *Genet. Res.* 13 (1969), 127–141, <https://doi.org/10.1017/S0016672300002846>: §5, p. 137.

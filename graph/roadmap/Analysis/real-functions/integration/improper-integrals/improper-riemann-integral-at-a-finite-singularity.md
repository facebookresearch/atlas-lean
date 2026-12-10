# Improper Riemann integral at a finite singularity

Let $a<b$ be real numbers and $f$ a real-valued function. At a singular right endpoint, with $f$ continuous on $[a,b)$, the improper integral has value

$$
\int_a^b f(x)\,dx=\lim_{t\to b^-}\int_a^t f(x)\,dx.
$$

At a singular left endpoint, with $f$ continuous on $(a,b]$, its value is

$$
\int_a^b f(x)\,dx=\lim_{t\to a^+}\int_t^b f(x)\,dx.
$$

In either case convergence means the indicated limit exists as a real number; otherwise the integral diverges.

If $c\in(a,b)$ and $f$ is continuous on $[a,b]$ except at $c$, take the two limits

$$
L=\lim_{s\to c^-}\int_a^s f(x)\,dx,
\qquad R=\lim_{t\to c^+}\int_t^b f(x)\,dx.
$$

The improper integral from $a$ to $b$ converges precisely when $L$ and $R$ both exist separately as real numbers. Its value is then $L+R$.

## Depends on

- [Rs Integral](../the-riemann-stieltjes-integral/rs-integral.md): the truncated intervals carry the proper integral with identity integrator.
- [Rs Sum id](../the-riemann-stieltjes-integral/rs-sum-id.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)

## Sources

- Gilbert Strang and Edwin Herman, *Calculus Volume 2*, OpenStax (2016), publisher’s online edition, content version `8dbc2ce`, [§3.7, “Improper Integrals,” definition, equations (3.19)–(3.21)](https://openstax.org/books/calculus-volume-2/pages/3-7-improper-integrals#fs-id1165042333401).

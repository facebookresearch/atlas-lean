# Harmonic-mean clock for a periodic population

Let $\nu : [0,\infty) \to (0,\infty)$ be the population size relative to a
fixed reference size. Suppose $\nu$ is continuous and $\nu(t+T_0)=\nu(t)$
for every $t \ge 0$, where $T_0>0$. Write $A$ for the neutral diffusion
clock and $\nu_H$ for the harmonic mean of the relative size over a period:

$$A(t)=\int_0^t \frac{ds}{\nu(s)}, \qquad \nu_H=\frac{T_0}{\displaystyle\int_0^{T_0}\frac{ds}{\nu(s)}}.$$

At the end of each whole cycle the clock agrees with that for constant
relative size $\nu_H$. More precisely, for every integer $k\ge 0$ and
$0\le r<T_0$,

$$A(kT_0)=\frac{kT_0}{\nu_H}, \qquad A(kT_0+r)=\frac{kT_0}{\nu_H}+A(r).$$

The difference $A(t)-t/\nu_H$ is bounded and $T_0$-periodic, and
$\lim_{t\to\infty}A(t)/t=1/\nu_H$.

## Depends on

- [Clock of the time-changed neutral diffusion](../../diffusion-theory/fixation-and-absorption-in-the-wright-fisher-dif/time-changed-neutral-diffusion-under-determinist.md)

## Proof depends on

None beyond elementary integration of continuous functions.

## Sources

The clock identities and limit are derived here. Compare the
[sinusoidal example](harmonic-mean-size-of-a-sinusoidal-population.md)
and the [discrete harmonic mean over generations](../../effective-population-size/effective-size-under-fluctuating-population-size.md).
The following credits are for the harmonic-mean convention only:

- S. Wright, *Size of population and breeding structure in relation to evolution*, Science 87 (1938), 430–431 (not read; unverified).
- A. Eriksson, B. Mehlig, M. Rafajlovic and S. Sagitov, *The total branch length of sample genealogies in populations of variable size*, Genetics 186 (2010), 601–611, <https://doi.org/10.1534/genetics.110.117135>, Equations 1, 4 and 37 (not read; unverified).

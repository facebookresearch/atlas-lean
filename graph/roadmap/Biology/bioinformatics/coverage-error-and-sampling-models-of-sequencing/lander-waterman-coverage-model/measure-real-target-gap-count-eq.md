# Gap census for a target genome

In a [sample](read-law.md) of $N\ge 0$ reads, each read independently comes from the target
with probability $p\in[0,1]$. Independently of these labels, the starting points are independent
and uniform on $[0,1)$. Each target read covers an arc of length $0<a<1$ on the target genome,
a circle of circumference $1$.

The [gap count](target-gap-count.md) $G$ counts target reads whose start $x$ has no target
start $y$ with $(y-x)\bmod 1\in(0,a]$. Coincident starts are counted separately when they
satisfy this condition. Put $K=\min(N,\lfloor 1/a\rfloor)$. For every integer $g\ge 0$,

$$P(G=g)=\sum_{k=g}^{K}(-1)^{k-g}\binom{k}{g}\binom{N}{k}\,p^k(1-ka)^{k-1}(1-pka)^{N-k}.$$

The sum is zero for $g>K$. At $k=0$ the factor $(1-ka)^{k-1}$ is taken to be $1$;
all zeroth powers are $1$. With no target reads, including when $N=0$, the count is zero.
Thus $G=0$ includes samples that do not give [complete coverage](measure-real-target-covered-eq.md).
For $N\ge 1$ and $p=1$, see the [pure-target case](measure-real-target-gap-count-one.md).

## Sources

- M. C. Wendl, K. Kota, G. M. Weinstock and M. Mitreva, *Coverage theories for metagenomic DNA sequencing based on a generalization of Stevens' theorem*, Journal of Mathematical Biology 67 (2013), pp. 1141–1161, §2.1, Theorem 1 (not read; unverified).

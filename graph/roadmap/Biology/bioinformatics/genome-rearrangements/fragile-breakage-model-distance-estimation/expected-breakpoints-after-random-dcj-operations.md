# Expected breakpoints after random DCJ operations

Let $n \ge 2$ be an integer and $V$ a set of $2n$ vertices with decidable equality.
An [augmented genome](augmented-genome.md) on $V$ is a perfect matching; its pairs are
called **adjacencies**. Fix such a genome $G$ and any subset $O$ of its adjacencies.
These are the observed adjacencies, and $a=|O|$ may be zero.

A [double cut-and-join (DCJ)](is-dcj.md) replaces two distinct adjacencies $AB,CD$ by
$AC,BD$ or $AD,BC$, leaving all other pairs unchanged. Every augmented genome on $V$
has exactly $n(n-1)$ distinct one-DCJ neighbours. In the mechanistic DCJ model,
$G_0=G$ and $G_{k+1}$ is [uniformly distributed](dcj-step.md) over the neighbours
of $G_k$ given the history through step $k$. In this [Markov chain](random-dcjlaw.md),
the [breakpoint count](num-breakpoints.md) $B_k$ is the number of pairs in $O$
absent from $G_k$.

**Expected breakpoints (Theorem 1).** For every integer $k \ge 0$,

$$
\mathbb E[B_k]=c(1-r^k),\qquad
c=a\frac{2n-2}{2n-1},\qquad r=1-\frac{1}{n-1}-\frac{1}{n}.
$$

**Distance estimator.** Suppose $n\ge 3$ and $a\ge 1$. The estimator concerns the
number of random moves, not the [minimum DCJ distance](../double-cut-and-join-distance/dcj-distance.md).
For a real input $B<c$, put

$$
T(B)=\frac{\log(1-B/c)}{\log r}.
$$

Then $T(\mathbb E[B_k])=k$ for every integer $k\ge 0$, and $c(1-r^{T(B)})=B$
for every real $B<c$, including negative values.

**Binary-sequence coding (Proposition).** Start with any binary sequence on a finite
nonempty set of $N$ sites with decidable equality. At each step
[flip one uniformly chosen site](random-flips.md). For every integer $k_s\ge 0$,
the number $D_{k_s}$ of sites differing from the starting sequence after $k_s$ flips satisfies

$$
\mathbb E[D_{k_s}]=\frac N2\left(1-\left(1-\frac2N\right)^{k_s}\right).
$$

Here $0^0=1$ when $N=2$ and $k_s=0$.

If $n\ge 3$ and $a\ge 1$, then for every integer $k\ge 0$ the right-hand side
equals $2\mathbb E[B_k]$ when evaluated at the following real parameters rather
than at integer site and flip counts:

$$
N=4c,\qquad k_s=\frac{k\log r}{\log(1-2/N)}.
$$

## Remarks

The source's claims beyond the statement above.

In the genome model for Theorem 1, the $a$ observed adjacencies between
consecutive genes on $2g$ extremities of $g$ genes are completed to a perfect matching
by adding telomeric and fictional vertices. The number of telomeres and the number of
fictional vertices are both $o(n)$ as $n$ grows (Eqs. 1–3) (not read; unverified).

Biller, Guéguen and Tannier give the approximations $N\approx 4a$
and $k_s\approx 4ka/n$ and report bias in the estimated distance when all absent
adjacencies are coded as sites or when none are (Proposition, Eq. 4) (not read; unverified).

## Sources

- P. Biller, L. Guéguen, E. Tannier, "Moments of genome evolution by Double Cut-and-Join", BMC Bioinformatics 16 (Suppl 14) (2015) S7, Theorem 1 (Eqs. 1–3), the distance estimator, and the Proposition (Eq. 4), <https://doi.org/10.1186/1471-2105-16-S14-S7>, PMCID PMC4602343.

# Recombination across consecutive intervals

Let $n \ge 0$ be an integer. At loci $0,\ldots,n$, let $J_i \in \{0,1\}$ record which of two parental haplotypes is copied. Suppose that on a measure space with measure $P$, the vector $J$ is almost everywhere measurable and has the law of a two-state Markov chain with initial probability $\Pr(J_0=0)=\alpha$ and probability $r_k$ of switching states from locus $k$ to locus $k+1$, from either state. Here $\alpha$ and each $r_k$ lie in $[0,1]$.

Define $\varphi_0=0$ and, for $0\le k<n$,

$$\varphi_{k+1}=r_k+(1-2r_k)\varphi_k.$$

For every $0\le i\le n$, the probability of copying a different haplotype at locus $i$ than at the first locus is

$$P\{J_i\ne J_0\}=\varphi_i.$$

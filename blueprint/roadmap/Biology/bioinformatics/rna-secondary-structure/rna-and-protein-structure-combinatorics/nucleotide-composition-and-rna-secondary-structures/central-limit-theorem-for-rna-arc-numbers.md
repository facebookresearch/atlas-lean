# Central limit theorem for RNA arc numbers

This page concerns the number of arcs (base pairs) in a uniformly random RNA secondary structure of given length, when every arc must be long enough and every stack must have a minimum length. It asks how this number is distributed for long structures, and what its mean and variance per nucleotide are.

**Setting.** An RNA secondary structure on $n$ nucleotides is a diagram on $\{1,\dots,n\}$ whose arcs (base pairs) $(i,j)$, $i<j$, are pairwise non-crossing and share no endpoints. It has *minimum arc-length* $\lambda$ if $j-i\ge\lambda$ for every arc, and is *$r$-canonical* if every stack (maximal run of nested parallel arcs $(i,j),(i+1,j-1),\dots$) has length at least $r$. Let $s^{[r]}_\lambda(n,l)$ count the $r$-canonical structures on $n$ nucleotides with minimum arc-length $\lambda$ and $l$ arcs, and let $\mathbf S^{[r]}_\lambda(x,y)=\sum_{n,l}s^{[r]}_\lambda(n,l)x^ny^l$. Let $s^{[r]}_\lambda(n)=\sum_l s^{[r]}_\lambda(n,l)$. A *uniformly random* such structure of length $n$ is each of these $s^{[r]}_\lambda(n)$ structures with the same probability, so it has $l$ arcs with probability $s^{[r]}_\lambda(n,l)/s^{[r]}_\lambda(n)$. For $y$ near $1$, the *dominant singularity* $\rho^{[r]}_\lambda(y)$ of $x\mapsto\mathbf S^{[r]}_\lambda(x,y)$ is its singularity nearest to $0$, which is positive and real. The notation $\xrightarrow{d}\mathcal N(0,1)$ means convergence in distribution to a standard Gaussian variable: for every real $x$, the probability that the left side is less than $x$ tends to $\frac{1}{\sqrt{2\pi}}\int_{-\infty}^{x}e^{-t^2/2}\,dt$. A speed of convergence $O(n^{-1/2})$ means that these probabilities differ from their limit by $O(n^{-1/2})$.

**Theorem.** For $1\le\lambda\le4$ and $1\le r\le3$, let $Y^{[r]}_{\lambda,n}$ be the number of arcs of a uniformly random $r$-canonical structure of length $n$ with minimum arc-length $\lambda$. There are constants $\mu^{[r]}_\lambda,\sigma^{[r]}_\lambda>0$, given by $\mu=-\theta'(0)/\theta(0)$ and $\sigma^2=(\theta'(0)/\theta(0))^2-\theta''(0)/\theta(0)$ where $\theta(s)=\rho^{[r]}_\lambda(e^s)$ and $\rho^{[r]}_\lambda(y)$ is the dominant singularity of $x\mapsto\mathbf S^{[r]}_\lambda(x,y)$, such that
$$\frac{Y^{[r]}_{\lambda,n}-\mu^{[r]}_\lambda n}{\sqrt{n}\,\sigma^{[r]}_\lambda}\xrightarrow{d}\mathcal N(0,1)$$
with speed of convergence $O(n^{-1/2})$.

Numerically, $\mu^{[1]}_2=0.2764$, $\mu^{[2]}_4=0.2865$, and for the biophysically realistic case $\lambda=4$, $r=3$ (hairpins with at least three unpaired bases, stacks of length at least three) $\mu^{[3]}_4=0.3113$ arcs per nucleotide with $(\sigma^{[3]}_4)^2=0.0793$.

## Expansion

Solving the quadratic gives an algebraic generating function with a square-root singularity $\rho^{[r]}_\lambda(y)$ that moves analytically with $y$ near $1$. A quasi-power argument (Bender's theorem with the Flajolet–Sedgewick transfer theorems) then yields the Gaussian limit for the number of arcs with mean and variance read off from $\rho$. The arc distribution of uniformly random structures with $\lambda=4$, $r=3$ closely matches that of minimum free energy structures folded from random sequences, which is why the combinatorial model is a useful proxy.

## Depends on

- [RNA secondary structure](../../nussinov-algorithm-for-rna-secondary-structure/is-structure.md)
- [Functional equation for canonical RNA structures](functional-equation-for-canonical-rna-structures.md)

## Proof depends on

- [Functional equation for canonical RNA structures](functional-equation-for-canonical-rna-structures.md)

## Sources

- C. L. Barrett, T. J. X. Li, C. M. Reidys, "RNA secondary structures having a compatible sequence of certain nucleotide ratios", arXiv:1603.03653 (2016), Section "RNA secondary structures", Theorem 8 and its table of $\mu^{[r]}_\lambda$ and $(\sigma^{[r]}_\lambda)^2$, <https://doi.org/10.48550/arXiv.1603.03653>.

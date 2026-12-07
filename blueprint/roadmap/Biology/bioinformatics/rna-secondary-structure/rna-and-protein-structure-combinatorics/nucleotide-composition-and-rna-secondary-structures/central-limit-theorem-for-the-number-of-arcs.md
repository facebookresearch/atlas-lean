# Central limit theorem for the number of arcs

This page asks how the number of arcs is distributed in a uniformly random $r$-canonical RNA secondary structure with minimum arc-length $\lambda$, as the length $n$ grows, for small values of $\lambda$ and $r$.

**Setting.** An RNA secondary structure on $n$ nucleotides is a diagram on $\{1,\dots,n\}$ whose arcs (base pairs) $(i,j)$, $i<j$, are pairwise non-crossing and share no endpoints. It has *minimum arc-length* $\lambda$ if $j-i\ge\lambda$ for every arc. It is *$r$-canonical* if every stack has length at least $r$, where a stack is a maximal run of nested parallel arcs $(i,j),(i+1,j-1),\dots$. Let $s^{[r]}_\lambda(n,l)$ count such structures with $l$ arcs, and let $\mathbf S^{[r]}_\lambda(x,y)=\sum_{n,l}s^{[r]}_\lambda(n,l)x^ny^l$. Here $x$ marks nucleotides and $y$ marks arcs. For $y$ near $1$, $\rho^{[r]}_\lambda(y)$ is the *dominant singularity* of $x\mapsto\mathbf S^{[r]}_\lambda(x,y)$, that is, its singularity closest to the origin, which is positive and real. $\mathcal N(0,1)$ is the standard normal distribution, and $\xrightarrow{d}$ is convergence in distribution as $n\to\infty$.

**Theorem.** *(2)* *(Central limit theorem.)* For $1\le\lambda\le4$ and $1\le r\le3$, let $Y^{[r]}_{\lambda,n}$ be the number of arcs of a uniformly random $r$-canonical structure of length $n$ with minimum arc-length $\lambda$. There are constants $\mu^{[r]}_\lambda,\sigma^{[r]}_\lambda>0$, given by $\mu=-\theta'(0)/\theta(0)$ and $\sigma^2=(\theta'(0)/\theta(0))^2-\theta''(0)/\theta(0)$ where $\theta(s)=\rho^{[r]}_\lambda(e^s)$ and $\rho^{[r]}_\lambda(y)$ is the dominant singularity of $x\mapsto\mathbf S^{[r]}_\lambda(x,y)$, such that

$$\frac{Y^{[r]}_{\lambda,n}-\mu^{[r]}_\lambda n}{\sqrt{n}\,\sigma^{[r]}_\lambda}\xrightarrow{d}\mathcal N(0,1)$$

with speed of convergence $O(n^{-1/2})$.

Numerically, $\mu^{[1]}_2=0.2764$, $\mu^{[2]}_4=0.2865$, and for the biophysically realistic case $\lambda=4$, $r=3$ (hairpins with at least three unpaired bases, stacks of length at least three) $\mu^{[3]}_4=0.3113$ arcs per nucleotide with $(\sigma^{[3]}_4)^2=0.0793$.

## Expansion

Solving the quadratic functional equation of [Functional equation for canonical RNA structures](functional-equation-for-canonical-rna-structures.md) gives an algebraic generating function with a square-root singularity $\rho^{[r]}_\lambda(y)$ that moves analytically with $y$ near $1$. A quasi-power argument (Bender's theorem with the Flajolet–Sedgewick transfer theorems) then yields the Gaussian limit for the number of arcs, with mean and variance read off from $\rho$. The arc distribution of uniformly random structures with $\lambda=4$, $r=3$ closely matches that of minimum free energy structures folded from random sequences, which is why the combinatorial model is a useful proxy.

## Depends on

- [RNA secondary structure](../../nussinov-algorithm-for-rna-secondary-structure/is-structure.md)

## Proof depends on

- [Functional equation for canonical RNA structures](functional-equation-for-canonical-rna-structures.md)

## Sources

- C. L. Barrett, T. J. X. Li, C. M. Reidys, "RNA secondary structures having a compatible sequence of certain nucleotide ratios", arXiv:1603.03653 (2016), Section "RNA secondary structures", Theorem 8 and its table of $\mu^{[r]}_\lambda$ and $(\sigma^{[r]}_\lambda)^2$, <https://doi.org/10.48550/arXiv.1603.03653>.

# Appendix recursion for conditional branch-size probabilities

Let $\Lambda$ be a nonzero finite measure on $[0,1]$. Let $g(n,k)$ be its [block-counting Green function](block-counting-green-function.md), let $p_{n,n'}$ be its [embedded jump probabilities](embedded-block-counting-jump-probabilities.md), and let $p^{(n)}[k,b]$ be its [conditional branch-size probabilities](conditional-branch-size-probabilities.md). The integer $n$ is the initial number of leaves, $k$ is a number of branches, and $b$ is a number of leaves subtended by the specified branch.

For integers $n>k\ge2$ and $1\le b\le n-(k-1)$,

$$
p^{(n)}[k,b]
=
\sum_{n'=k}^{n-1}
p_{n,n'}\frac{g(n',k)}{g(n,k)}
\left(
\mathbf 1_{\{b>n-n'\}}
\frac{b-(n-n')}{n'}
p^{(n')}[k,b-(n-n')]
+
\mathbf 1_{\{b<n'\}}
\frac{n'-b}{n'}
p^{(n')}[k,b]
\right).
$$

Here $n'$ is the block count after the first jump, and $\mathbf 1_{\{A\}}$ is $1$ if condition $A$ holds and $0$ otherwise. The case $k=n$ is covered by the separate [boundary conditions](conditional-branch-size-boundaries.md). The conditioning domain of this display remains an expansion requirement.

## Depends on

- [Generator of the Λ-coalescent block-counting process](../../coalescents/block-counting-generator.md)
- [Embedded jump probabilities of the Λ-coalescent block-counting process](embedded-block-counting-jump-probabilities.md)
- [Green function of the Λ-coalescent block-counting process](block-counting-green-function.md)
- [First-jump recursion for the block-counting Green function](block-counting-green-function-recursion.md)
- [Conditional branch-size probabilities at a coalescent level](conditional-branch-size-probabilities.md)
- [Boundary conditions for conditional branch-size probabilities](conditional-branch-size-boundaries.md)

## Proof depends on

- The Appendix's conditional first-jump identity, arXiv:1305.6043, display conditioning.
- The first-jump decomposition in the proof of the Appendix proposition, arXiv:1305.6043, label prop:r.
- The proof's two alternatives for the initial $(n-n'+1)$-split, according to whether it occurs among lineages subtended by the specified branch or among the other lineages.

## Expansion

- State the domain on which the conditional first-jump identity and the recursion are well-defined, including the denominator $g(n,k)$ and every conditional probability at a starting state $n'$.
- Resolve terms for which $g(n',k)=0$ without multiplying an undefined conditional probability by zero.
- Resolve branch-size arguments outside their defining range in inactive indicator terms without imposing a convention absent from the source.
- Put the conditional first-jump identity and the two alternatives in the Appendix proof on dependency pages.
- A recursion explicitly restricted to visited levels belongs to the [level-decomposition expansion](level-decomposition-of-the-expected-spectrum.md); it is not asserted by this display.

## Sources

- M. Birkner, J. Blath and B. Eldon, Statistical properties of the site-frequency spectrum associated with Λ-coalescents, Genetics 195 (2013), 1037–1053. <https://doi.org/10.1534/genetics.113.156612> Locator: Appendix, “A recursion for $p^{(n)}[k,b]$,” conditional first-jump display, recursion, and proposition proof; arXiv:1305.6043, labels conditioning, prop:r, and eq:rnk.

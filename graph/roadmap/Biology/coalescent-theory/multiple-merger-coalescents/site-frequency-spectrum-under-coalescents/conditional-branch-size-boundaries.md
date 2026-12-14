# Boundary conditions for conditional branch-size probabilities

Let $\Lambda$ be a nonzero finite measure on $[0,1]$. Consider its coalescent started from an integer $n\ge2$ leaves, and use the [conditional branch-size probabilities](conditional-branch-size-probabilities.md). For an integer $k$ with $2\le k\le n$, these probabilities are conditional on the event $H_k$ that the [block-counting process](../../coalescents/block-counting-generator.md) reaches $k$; the conditional law is used only when $\mathbb P_n(H_k)>0$.

For positive integers $b$,

$$
p^{(n)}[n,b]=\delta_{1b},
$$

and

$$
p^{(n)}[k,b]=0
\qquad\text{if }b>n-(k-1).
$$

Here $\delta_{1b}$ is $1$ if $b=1$ and $0$ otherwise. The second display specifies the source's zero values beyond the range in the definition; neither display assigns a conditional law on $H_k$ when that event has probability zero.

## Depends on

- [Generator of the Λ-coalescent block-counting process](../../coalescents/block-counting-generator.md)
- [Conditional branch-size probabilities at a coalescent level](conditional-branch-size-probabilities.md)

## Proof depends on

- The boundary conditions stated in the Appendix proposition on $p^{(n)}[k,b]$, arXiv:1305.6043, label prop:r.

## Expansion

- Put the proof steps behind the source's “obvious boundary conditions” on dependency pages. The source's displayed boundary values do not define conditioning on an event of probability zero.

## Sources

- M. Birkner, J. Blath and B. Eldon, Statistical properties of the site-frequency spectrum associated with Λ-coalescents, Genetics 195 (2013), 1037–1053. <https://doi.org/10.1534/genetics.113.156612> Locator: Appendix, “A recursion for $p^{(n)}[k,b]$,” boundary conditions in the proposition; arXiv:1305.6043, label prop:r.

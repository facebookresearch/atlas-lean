# Mutation family counts in the Galton–Watson tree

Fix $1<\alpha<2$ and $\theta>0$, and take the Galton–Watson genealogy with the stable reduced-tree offspring law and one ancestor at time zero. Conditional on this tree, put independent Poisson marks on its branches, with intensity $\theta e^{-s}\,ds$ on each branch in Galton–Watson time $s$. This is the pullback of constant intensity $\theta\,dr$ under the change of coordinate $r=1-e^{-s}$ from $[0,\infty)$ to $[0,1)$. Thus $\theta$ is a rate per unit of $r$, not a rate per unit of coalescent time. For $t>0$ and a positive integer $k$, let $M_k^{\mathrm{GW}}(t)$ be the number of marks at times $0\le s<t$ that lie on the paths from the root to exactly $k$ individuals alive at time $t$.

## Depends on

- [The Galton–Watson process with the stable reduced-tree offspring law](stable-tree-galton-watson-process.md)

## Proof depends on

None.

## Sources

- J. Berestycki, N. Berestycki and J. Schweinsberg, "Beta-coalescents and continuous stable random trees", Ann. Probab. 35 (2007), 1835–1887, doi:10.1214/009117906000001114, Section 5.1 (reduced trees) and Section 6.1 (change of time, marking intensity, and family count), arXiv:math/0602113v3, p. 42 for Section 6.1.

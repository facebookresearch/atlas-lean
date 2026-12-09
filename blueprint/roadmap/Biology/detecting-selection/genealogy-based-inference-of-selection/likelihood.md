# Likelihood of the selection coefficient given the local tree

For lineage data $D$,
state frequencies `freq`, a trajectory chain $c$ and $n + 1$ epochs, the weighted sum

$$P(C \mid s) = \sum_{x} P(C \mid X = x)\, P(X = x \mid s)$$

over all $|\sigma|^{n+1}$ state paths $x = (x_0, \dots, x_n)$, with
$P(C \mid X = x)$ = `treeLikelihood D (n + 1) (freqPath freq x)` and the trajectory weight
$P(X = x \mid s)$ = `trajectoryProb c n x`, a probability when `init` and each `trans i y` are
probability vectors.

## Sources

- A. J. Stern, P. R. Wilton and R. Nielsen, PLoS Genet. 15 (2019) e1008384, Materials and methods, Eq. (9).

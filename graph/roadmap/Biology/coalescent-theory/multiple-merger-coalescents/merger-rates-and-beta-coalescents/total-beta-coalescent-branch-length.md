# Total branch length of a finite Beta-coalescent genealogy

Fix $1<\alpha<2$ and a positive integer $n$. Run the $\mathrm{Beta}(2-\alpha,\alpha)$-coalescent on $\{1,\ldots,n\}$ backward from the singleton partition, with one ancestral lineage per block. For each integer $b$ with $2\le b\le n$, let $D_b$ be the total elapsed time spent with exactly $b$ blocks, with $D_b=0$ if the process skips that block count. The total branch length up to the first time all labels share one ancestor is

$$
L_n=\sum_{b=2}^n bD_b.
$$

This excludes the single lineage above the common ancestor and gives $L_1=0$ by the empty-sum convention.

## Depends on

- [The Beta-coalescent measure on the unit interval](beta-lambda.md)
- [The Beta-coalescent on a finite sample](beta-2-alpha-alpha-coalescent-n-sample-chains-pa.md)

## Proof depends on

None.

## Sources

- J. Berestycki, N. Berestycki and J. Schweinsberg, "Small-time behavior of beta coalescents", Ann. Inst. Henri Poincaré Probab. Stat. 44 (2008), 214–238, doi:10.1214/07-AIHP103, Section 1.5, p. 220.

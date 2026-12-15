# Transfer entropy is conditional mutual information

Let $U$ be the next target value,
$X$ the target history and $Y$ the source history. Let $p$ be any joint law of $(U,X,Y)$ on
$A\times A^k\times B^k$, for finite $A,B$ and a history length $k\ge 0$.
Write $T$ for its transfer entropy in bits, $r=p(\cdot\mid x,y)$ and $s=p(\cdot\mid x)$.

1. $T=\sum_{x,y}p(x,y)\sum_a r(a)\log_2(r(a)/s(a))$: the two-history law is the first
   argument of the divergence, the target-history law the second. Zero-weight terms contribute zero.
2. $T=I(U;Y\mid X)$, computed by `finiteConditionalMutualInformation` on the law of $(U,Y,X)$.
3. $T\ge 0$.
4. $T=0$ exactly when $p(a,x,y)p(x)=p(a,x)p(x,y)$ for every $a,x,y$; equivalently,
   $U$ and $Y$ are conditionally independent given $X$.

The second identity is proved here; the last two claims then follow from the corresponding
results for finite conditional mutual information.

## Sources

- T. Schreiber, *Measuring Information Transfer*, Phys. Rev. Lett. 85 (2000), 461–464; Eqs. (1) and (4) of arXiv:nlin/0001042v1 give the conditional divergence in item 1.
- O. Stetter, D. Battaglia, J. Soriano and T. Geisel, PLoS Comput. Biol. 8 (2012), e1002653, Methods, text after Eq. (9), for the transition-law comparison and its zero criterion.

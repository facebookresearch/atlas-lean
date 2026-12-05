# The base-p wreath subgroup has prime-to-p index

Let $W_0=1$ act on one letter and let $W_{r+1}=W_r\wr\Sigma_p$ act on
$p$ blocks of size $p^r$, with $W_r$ acting in each block. If
$m=\sum_r a_r p^r$ is the base-$p$ expansion, the product
$G_m=\prod_r W_r^{a_r}$ acting on disjoint blocks embeds in $\Sigma_m$
with prime-to-$p$ index, and hence contains a Sylow $p$-subgroup of
$\Sigma_m$.

## Proof sketch

The block action is faithful. The order recurrence
$|W_{r+1}|=|W_r|^p p!$ gives $v_p(|W_r|)=(p^r-1)/(p-1)$. Counting
multiples of each $p^j$ in $m!$ gives

$$
v_p(m!)=\sum_{j\ge1}\left\lfloor\frac{m}{p^j}\right\rfloor
=\sum_r a_r\frac{p^r-1}{p-1}=v_p(|G_m|).
$$

A Sylow $p$-subgroup of $G_m$ therefore has the full $p$-power order in
$\Sigma_m$.

## Depends on

- [Sylow p-subgroup: a maximal p-subgroup](../../../../../../GroupTheory/sylow-and-hall-subgroups/sylow-theorems/sylow-subgroup.md)

## Proof depends on

- [Sylow existence](../../../../../../GroupTheory/sylow-and-hall-subgroups/sylow-existence.md)

## Sources

- C. Rezk, [*The congruence criterion for power operations in Morava E-theory*](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), Homology, Homotopy and Applications 11(2) (2009), 327–379, proof of Proposition 3.9, p. 338 (arXiv v2 proof of Proposition 3.17), for the wreath-block group; the ambient Sylow subgroup is that of $\Sigma_m$.

# The fertility-weighted zygote law

Consider one autosomal biallelic locus with unordered genotypes $\mathcal G=\{AA,Aa,aa\}$ and
allele-$A$ content $q(AA)=1$, $q(Aa)=\tfrac12$, $q(aa)=0$. Let $u$ and $v$ be the genotype
distributions of adult males and females, respectively. Under random encounter a mating pair
$(g_m,g_f)$ forms with probability $u(g_m)v(g_f)$ and has fertility $f(g_m,g_f)\ge0$.
The mean fertility is

$$\bar f(u,v)=\sum_{g_m,g_f\in\mathcal G}u(g_m)v(g_f)f(g_m,g_f).$$

For $\bar f(u,v)>0$, the zygote law of the next generation is the fertility-weighted mixture
of Mendelian offspring laws:

$$z(g)=\frac1{\bar f(u,v)}\sum_{g_m,g_f\in\mathcal G}u(g_m)v(g_f)f(g_m,g_f)M(g\mid g_m,g_f),\qquad g\in\mathcal G.$$

Here $M(\cdot\mid g_m,g_f)$ is the law of the unordered genotype formed by drawing one gamete
from each parent independently. A parent of genotype $h$ transmits $A$ with probability $q(h)$.

## Depends on

- [The simplex of type frequencies](../../../coalescent-theory/multiple-merger-coalescents/site-frequency-spectrum-under-coalescents/freq-simplex.md)
- [Mendel's law of segregation](../../hardy-weinberg-law/transmit.md)
- [Random union of a female and a male gamete](../bind-map-prod-mk-apply.md)

## Sources

- K. E. Holsinger, M. W. Feldman and L. Altenberg, *Selection for increased mutation rates
  with fertility differences between matings*, Genetics 112 (1986), 909–922, Appendix,
  steps 1–3 (mating weights and normalization). The authors use the same genotype
  frequencies in both sexes. Here the weights are written for two parental distributions
  and segregation at one locus without mutation.
- R. Bürger, *The Mathematical Theory of Selection, Recombination, and Mutation*, Wiley (2000) (fertility selection).
- W. J. Ewens, *Mathematical Population Genetics I. Theoretical Introduction*, 2nd ed., Springer (2004), <https://link.springer.com/book/10.1007/978-0-387-21822-9> (fertility selection).

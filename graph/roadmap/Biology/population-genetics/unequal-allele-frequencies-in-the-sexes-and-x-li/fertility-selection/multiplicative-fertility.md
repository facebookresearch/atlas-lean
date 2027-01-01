# Multiplicative fertility reduces to sex-differential viability selection

In the [fertility-weighted zygote law](zygote-law.md), let $u$ and $v$ be the male and female
genotype distributions on $\mathcal G=\{AA,Aa,aa\}$ and $q(g)$ the probability that genotype
$g$ transmits $A$. Suppose the fertility of a male of genotype $g_m$ and a female of genotype
$g_f$ is $f(g_m,g_f)=a(g_m)b(g_f)$, where $a,b\colon\mathcal G\to[0,\infty)$ satisfy

$$\sum_g u(g)a(g)>0,\qquad \sum_g v(g)b(g)>0.$$

Then the zygote law $z$ is the law produced by random union of gametes from males reweighted
by the viabilities $a$ and females reweighted by the viabilities $b$. With the respective
frequencies of $A$ given by

$$p_m=\frac{\sum_g u(g)a(g)q(g)}{\sum_g u(g)a(g)},\qquad p_f=\frac{\sum_g v(g)b(g)q(g)}{\sum_g v(g)b(g)},$$

the unordered genotype probabilities are

$$z(AA)=p_mp_f,\qquad z(Aa)=p_m(1-p_f)+(1-p_m)p_f,\qquad z(aa)=(1-p_m)(1-p_f).$$

## Depends on

- [The fertility-weighted zygote law](zygote-law.md)
- [Sex-differential viability selection](../sex-differential-viability-selection-dioecy.md)
- [Reweighting a distribution by viabilities](../../selection-theorems-and-social-evolution/natural-selection-fisher-s-theorem-and-the-price/select.md)
- [Offspring genotype law with separate sexes](../offspring.md)

## Proof depends on

- [Gamete law equals the allele frequency](../../hardy-weinberg-law/gamete-apply.md)
- [The two-sex offspring law is the product of the gamete laws](../offspring-apply.md)

## Sources

- K. E. Holsinger, M. W. Feldman and L. Altenberg, *Selection for increased mutation rates
  with fertility differences between matings*, Genetics 112 (1986), 909–922, p. 913,
  on multiplicative fertilities. They give the reduction for a common genotype distribution
  before selection and credit W. F. Bodmer, *Differential fertility in population genetics
  models*, Genetics 51 (1965), 411–424 (not read; unverified). The one-generation formulation
  here allows different starting distributions.
- R. Bürger, *The Mathematical Theory of Selection, Recombination, and Mutation*, Wiley (2000) (fertility selection).
- W. J. Ewens, *Mathematical Population Genetics I. Theoretical Introduction*, 2nd ed., Springer (2004), <https://link.springer.com/book/10.1007/978-0-387-21822-9> (fertility selection).

# Approach to random-mating equilibrium in an autotetraploid population

Consider a large autotetraploid population with two allelomorphs $A$ and $a$ at one locus that mates at random, in
which the gametes of all plants are pooled in each generation. The page assumes that each zygote contributes
gametes to the pool in proportion to its frequency. Each zygote forms gametes of two of its four factors by
Haldane's Table I for tetraploids: $A^3a$ gives $1A^2 : 1Aa$, $A^2a^2$ gives $1A^2 : 4Aa : 1a^2$ and $Aa^3$ gives
$1Aa : 1a^2$, while the homozygotes $A^4$ and $a^4$ give only $A^2$ and only $a^2$ gametes. Let the $n$th
generation produce gametes in the proportions $x_nAA : 2y_nAa : z_naa$, where $x_n + 2y_n + z_n = 1$. Then the
$(n+1)$th generation consists of the zygotes

$$x_n^2A^4 : 4x_ny_nA^3a : (4y_n^2 + 2x_nz_n)A^2a^2 : 4y_nz_nAa^3 : z_n^2a^4,$$

and its gametes satisfy

$$x_{n+1} = x_n + \tfrac23(y_n^2 - x_nz_n), \qquad y_{n+1} = y_n - \tfrac23(y_n^2 - x_nz_n), \qquad
z_{n+1} = z_n + \tfrac23(y_n^2 - x_nz_n).$$

With $t_n = y_n^2 - x_nz_n$, this gives $t_{n+1} = \frac13t_n$, so $t_n = 3^{-n}t_0$. If $u$ is the ratio of $A$
to $a$, then $x_n + y_n = \frac{u}{u+1}$, $y_n + z_n = \frac{1}{u+1}$ and $t_n = y_n - \frac{u}{(u+1)^2}$, so that

$$x_n = \frac{u^2}{(u+1)^2} - 3^{-n}t_0, \qquad y_n = \frac{u}{(u+1)^2} + 3^{-n}t_0, \qquad
z_n = \frac{1}{(u+1)^2} - 3^{-n}t_0.$$

## Remarks

Haldane considers orthoploids, polyploids that contain an even number of sets of chromosomes, and autopolyploids
in which a chromosome is equally likely to pair with any of two or more others (Haldane, p. 359). He computes the
gametic series by counting choices of factors: from a zygote $A^ra^{2m-r}$ of a $2m$-ploid, $m$ factors can be
chosen in $(2m)!/(m!)^2$ ways and a gamete $A^sa^{m-s}$ in
$\frac{r!}{(r-s)!\,s!}\cdot\frac{(2m-r)!}{(m-r+s)!\,(m-s)!}$ ways, so that the probability of that gamete is
$\frac{(m!)^2\,(2m-r)!\,r!}{(2m)!\,(m-s)!\,(m-r+s)!\,s!\,(r-s)!}$ (pp. 359–361). Table I (p. 360) lists the series
for $2m = 4$, $6$, $8$, $10$, $12$ and $16$, those for $2m = 4$ being the ones in the statement; Haldane notes that
the results for tetraploids and octoploids had been given by Muller (1914) and Lawrence (1929), and that the
gametic output of homozygotes, which he omits from the table, is of one kind only, as an $A^{10}$ decaploid
produces only $A^5$ gametes (p. 359). Compare
[Hypergeometric distribution](../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/hypergeometric-distribution/hypergeometric.md)
and
[Marked items in a uniform random sample](../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/hypergeometric-distribution/marked-items-in-a-uniform-random-sample.md).

Haldane observes, of random mating in a large population, that whatever the mating system the ratio $u$ of the
dominant allelomorph to the recessive one stays the same, and that all the plants' gametes may legitimately be
treated as pooled generation by generation, since doing so plainly leaves unchanged how often each type of gamete is
paired (p. 363). To compute how fast equilibrium is approached, he begins with a tetraploid population whose gametes,
pooled in generation $n$, stand in the ratio $x_nAA : 2y_nAa : z_naa$, with $x_n + 2y_n + z_n = 1$ (p. 365). Haldane does
not state that each zygote contributes gametes to the pool in proportion to its frequency; the page adds that
hypothesis. His theorem: for a $2m$-ploid mating at random, at equilibrium the gametes occur in the proportions
given by expanding $(uA + 1a)^m$ and the zygotic types in those given by expanding $(uA + 1a)^{2m}$ (p. 363); its
proof concludes that the population is therefore in equilibrium (p. 364). For a tetraploid these are the
gametes $u^2AA : 2uAa : 1aa$ and the zygotes $u^4A^4 : 4u^3A^3a : 6u^2A^2a^2 : 4uAa^3 : 1a^4$ (p. 363). A diploid
population reaches equilibrium for an autosomal factor after one generation, but an autosomal factor in a
polyploid does not (p. 364); compare [Hardy–Weinberg proportions](offspring-apply.md). From the formulas above
Haldane concludes that the approach to equilibrium is very rapid: for a population originally consisting only of
the homozygotes $A^4$ and $a^4$, $u = 1$ and $t_0 = -\frac14$, and the percentages of homozygotes in successive
generations are $100$, $50$, $22.\dot2$, $15.43$, $13.44$, $12.81$, $12.60$, and so on, with final value $12.50$
(p. 365).

Haldane treats separately the random assortment of chromatids, under which both chromosomes of a gamete can derive
from one chromosome of the zygote (double reduction). The gametic series then differ, a zygote $Aaaa$ giving
$1AA : 12Aa : 15aa$, and the stable pooled gametic series of a random-mating tetraploid population is
$(5u^2 + u)AA : 8uAa : (u + 5)aa$ (pp. 369–370).

## Proof sketch

This is Haldane's printed argument (p. 365). After the zygotes of generation $n + 1$, as in the statement, he writes
$x_{n+1} = x_n^2 + 2x_ny_n + \frac23y_n^2 + \frac13x_nz_n = x_n + \frac23(y_n^2 - x_nz_n)$,
$y_{n+1} = x_ny_n + \frac43y_n^2 + \frac23x_nz_n + y_nz_n = y_n - \frac23(y_n^2 - x_nz_n)$ and
$z_{n+1} = \frac23y_n^2 + \frac13x_nz_n + 2y_nz_n + z_n^2 = z_n + \frac23(y_n^2 - x_nz_n)$. With
$t_n = y_n^2 - x_nz_n$ he writes $t_{n+1} = (y_n - \frac23t_n)^2 - (x_n + \frac23t_n)(z_n + \frac23t_n) = \frac13t_n$,
so $t_n = 3^{-n}t_0$. With $u$ the ratio of $A$ to $a$ he writes $x_n + y_n = \frac{u}{u+1}$,
$y_n + z_n = \frac{1}{u+1}$ and
$t_n = y_n^2 - \bigl(\frac{u}{u+1} - y_n\bigr)\bigl(\frac{1}{u+1} - y_n\bigr) = y_n - \frac{u}{(u+1)^2}$, from which
the three formulas for $x_n$, $y_n$ and $z_n$ follow.

## Sources

- J. B. S. Haldane, "Theoretical genetics of autopolyploids", *Journal of Genetics* 22 (1930), 359–372,
  <https://doi.org/10.1007/BF02984197>, read in the scan of the Indian Academy of Sciences' archive of the journal:
  p. 359, orthoploids, autopolyploids and the output of homozygotes; p. 360, Table I; pp. 360–361, the general
  gametic series; p. 363, the constant ratio $u$, the pooling of gametes and the equilibrium theorem for
  $2m$-ploids with its tetraploid case; p. 364, its proof and the comparison with diploids; p. 365, the rate of
  approach to equilibrium in a tetraploid and the example; pp. 369–370, double reduction.

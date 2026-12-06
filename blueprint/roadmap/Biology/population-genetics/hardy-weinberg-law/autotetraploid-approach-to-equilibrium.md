# Approach to random-mating equilibrium in an autotetraploid population

Consider a large autotetraploid population with two allelomorphs $A$ and $a$ at one locus that mates at random, in
which the gametes of all plants are pooled in each generation and each zygote contributes gametes to the pool in
proportion to its frequency; the last condition is added here, and Haldane's calculation (p. 365) assumes it. Each
zygote forms gametes of two of its four factors by Haldane's Table I for tetraploids: $A^3a$ gives
$1A^2 : 1Aa$, $A^2a^2$ gives $1A^2 : 4Aa : 1a^2$ and $Aa^3$ gives $1Aa : 1a^2$, while the homozygotes $A^4$ and
$a^4$ give only $A^2$ and only $a^2$ gametes. Let the $n$th generation produce gametes in the proportions
$x_nAA : 2y_nAa : z_naa$, where $x_n + 2y_n + z_n = 1$. Then the $(n+1)$th generation consists of the zygotes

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
for $2m = 4$; Haldane notes that the results for tetraploids and octoploids had been given by Muller (1914) and
Lawrence (1929), and that the gametic output of homozygotes, which he omits from the table, is of one kind only, as
an $A^{10}$ decaploid produces only $A^5$ gametes (p. 359).

Under any system of mating the ratio $u$ of $A$ to $a$ stays the same, and the gametes of all plants may be
regarded as pooled in each generation, as this does not change the numbers of pairings of each type of gamete
(p. 363). Haldane states that when equilibrium is reached under random mating of a $2m$-ploid, the gametes are
produced in the proportions of the expansion of $(uA + 1a)^m$ and the zygotes in those of $(uA + 1a)^{2m}$, and
proves that a population in these proportions is in equilibrium (pp. 363–364). For a tetraploid these are the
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

This is Haldane's argument (p. 365). He lists the zygotes of generation $n + 1$ formed from the pooled gametes of
generation $n$, as in the statement, and collects the gametes of each zygote by Table I, which gives
$x_{n+1} = x_n^2 + 2x_ny_n + \frac23y_n^2 + \frac13x_nz_n$,
$y_{n+1} = x_ny_n + \frac43y_n^2 + \frac23x_nz_n + y_nz_n$ and
$z_{n+1} = \frac23y_n^2 + \frac13x_nz_n + 2y_nz_n + z_n^2$, which equal the expressions in the statement. Then
$t_{n+1} = (y_n - \frac23t_n)^2 - (x_n + \frac23t_n)(z_n + \frac23t_n) = \frac13t_n$. Substituting
$x_n = \frac{u}{u+1} - y_n$ and $z_n = \frac{1}{u+1} - y_n$ into $t_n$ gives $t_n = y_n - \frac{u}{(u+1)^2}$, and the
three formulas follow.

## Expansion

The following are derived here, not stated in the sources.

- Table I's series are hypergeometric: the number of factors $A$ in a gamete of a zygote $A^ra^{4-r}$ has the
  [hypergeometric distribution](../../../Probability/distributions/discrete/hypergeometric-distribution/hypergeometric.md)
  (`ProbabilityTheory.hypergeometric`) with $N = 4$ items, $K = r$ of them marked, and $n = 2$ draws, as in
  [Marked items in a uniform random sample](../../../Probability/distributions/discrete/hypergeometric-distribution/marked-items-in-a-uniform-random-sample.md)
  with the gamete's two factors as the sample. Haldane's general series is the case $N = 2m$, $K = r$, $n = m$:
  $\frac{(m!)^2\,(2m-r)!\,r!}{(2m)!\,(m-s)!\,(m-r+s)!\,s!\,(r-s)!} = \binom{r}{s}\binom{2m-r}{m-s}\Big/\binom{2m}{m}$
  for $\max(0, r - m) \le s \le \min(r, m)$.
- The step from Haldane's expanded recursions to the statement's form uses $x_n + 2y_n + z_n = 1$: for instance
  $x_n = x_n(x_n + 2y_n + z_n) = x_n^2 + 2x_ny_n + x_nz_n$, so
  $x_n^2 + 2x_ny_n + \frac23y_n^2 + \frac13x_nz_n - x_n = \frac23(y_n^2 - x_nz_n)$, and likewise for $y_{n+1}$ and
  $z_{n+1}$. In the product for $t_{n+1}$ the terms in $t_n^2$ cancel, leaving
  $t_n - \frac23t_n(2y_n + x_n + z_n) = \frac13t_n$.
- Write $p = x_n + y_n = \frac{u}{u+1}$ for the frequency of $A$ and $g_n = (z_n, 2y_n, x_n)$ for the law of the
  number of factors $A$ in a gamete of generation $n$. Since $p^2 = x_n^2 + 2x_ny_n + y_n^2$ and
  $x_n = x_n^2 + 2x_ny_n + x_nz_n$, $t_n = p^2 - x_n$, so $x_{n+1} = \frac13x_n + \frac23p^2$, and
  $g_n - g_* = 3^{-n}(g_0 - g_*)$ with $g_* = ((1 - p)^2, 2p(1 - p), p^2)$, the binomial law
  $\operatorname{Bin}(2, p)$. These formulas also hold when $a$ is absent ($p = 1$), where $u$ is not defined:
  then $x_n = 1$ and $t_n = 0$ for every $n$.
- The zygotes formed from the gametes of generation $n$ have the law $g_n * g_n$ of the sum of two independent
  draws from $g_n$, and $g_* * g_* = \operatorname{Bin}(4, p)$. Convolution with a probability vector does not
  increase the $\ell^1$ norm, so
  $\|g_n * g_n - g_* * g_*\|_1 \le 2\|g_n - g_*\|_1 = 8 \cdot 3^{-n}|t_0|$, and in total variation (half the
  $\ell^1$ distance)
  $d_{\mathrm{TV}}(g_n * g_n, \operatorname{Bin}(4, p)) \le 4 \cdot 3^{-n}|x_0 - p^2|$. The zygote deviation is not
  a fixed multiple of $3^{-n}$ in general: $g_n * g_n - g_* * g_*$ also contains the term
  $(g_n - g_*) * (g_n - g_*)$, of order $9^{-n}$.
- The percentages in Haldane's example are $100(x_n^2 + z_n^2)$ for the zygotes formed from generation $n$, with
  $x_n = z_n = \frac14 + \frac14 \cdot 3^{-n}$: $50$, $200/9 = 22.\dot2$, $15.43$, $13.44$, $12.81$, $12.60$,
  tending to $12.5$.

## Sources

- J. B. S. Haldane, "Theoretical genetics of autopolyploids", *Journal of Genetics* 22 (1930), 359–372,
  <https://doi.org/10.1007/BF02984197>, read in the scan of the Indian Academy of Sciences' archive of the journal:
  p. 359, orthoploids, autopolyploids and the output of homozygotes; p. 360, Table I; pp. 360–361, the general
  gametic series; p. 363, the constant ratio $u$, the pooling of gametes and the equilibrium theorem for
  $2m$-ploids with its tetraploid case; p. 364, its proof and the comparison with diploids; p. 365, the rate of
  approach to equilibrium in a tetraploid and the example; pp. 369–370, double reduction.

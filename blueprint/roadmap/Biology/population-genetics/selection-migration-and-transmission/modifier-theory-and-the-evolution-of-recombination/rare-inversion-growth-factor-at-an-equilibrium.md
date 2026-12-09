# Growth factor of a rare recombination-suppressing inversion at a continent–island equilibrium

Two diallelic loci, with alleles $A, a$ and $B, b$, lie on haploid chromosomes; let
$x = (x_1, x_2, x_3, x_4)$ be the frequencies of the haplotypes $AB$, $Ab$, $aB$, $ab$ among zygotes, with
$x_i \ge 0$ and $\sum_i x_i = 1$. One generation has three steps. Migration replaces a fraction
$m \in [0, 1)$ of the population by migrants that carry $ab$, giving $z = (1 - m)x + m(0, 0, 0, 1)$.
[Haploid selection](../../selection-theorems-and-social-evolution/natural-selection-fisher-s-theorem-and-the-price/select.md)
with the multiplicative viabilities $w_1 = (1 + s_A)(1 + s_B)$, $w_2 = 1 + s_A$, $w_3 = 1 + s_B$ and
$w_4 = 1$, where $s_A, s_B > 0$ are the advantages of the locally adapted alleles $A$ and $B$, gives
$y_i = w_iz_i/\bar w$, with the
[mean fitness](../../selection-theorems-and-social-evolution/natural-selection-fisher-s-theorem-and-the-price/mean-fitness.md)
$\bar w = \sum_i w_iz_i$. [Random mating with recombination](../../linkage-and-recombination/linkage-disequilibrium-and-haldane-s-map-functio/recombine.md)
with recombination fraction $r \in [0, 1/2]$ turns $y$ into the zygote frequencies $x'$ of the next
generation. Let $x^*$ be an equilibrium of this map with $x_1^* > 0$, and let $z^*$, $y^*$ and $\bar w^*$ be
the values of $z$, $y$ and $\bar w$ at $x^*$.

A new chromosome inversion carries $A$ and $B$. It has the viability $w_1$ of $AB$ and no other effect on
fitness or transmission (no cost in heterokaryotypes and no meiotic drive), it is absent from the migrants,
and it does not recombine with standard chromosomes, so it is transmitted intact. With the inversion at
frequency $u$ among zygotes and the standard haplotypes at frequencies $x$, $\sum_i x_i + u = 1$, migration
takes $u$ to $(1 - m)u$, selection takes this to $(1 - m)w_1u/\bar w_u$, where
$\bar w_u = \sum_i w_iz_i + (1 - m)w_1u$ is the mean fitness after migration, and recombination leaves it
unchanged. So one generation multiplies $u$ by $(1 - m)w_1/\bar w_u$. At the resident equilibrium,
$x = x^*$ and $u = 0$, this factor is the growth factor of a rare inversion,

$$\lambda = \frac{(1 - m)\,w_1}{\bar w^*}.$$

Then $\lambda > 1$ when recombination decreases the frequency of $AB$, that is, when $x_1^* < y_1^*$, and
$\lambda = 1$ when $r = 0$.

## Depends on

- [One generation of haploid selection](../../selection-theorems-and-social-evolution/natural-selection-fisher-s-theorem-and-the-price/select.md)
- [Mean fitness of a population](../../selection-theorems-and-social-evolution/natural-selection-fisher-s-theorem-and-the-price/mean-fitness.md)
- [Random mating with recombination](../../linkage-and-recombination/linkage-disequilibrium-and-haldane-s-map-functio/recombine.md)

## Proof depends on

- [Classical form of the recombination recursion](../../linkage-and-recombination/linkage-disequilibrium-and-haldane-s-map-functio/recombine-eq-sub.md)
- [Positivity of mean fitness on the simplex](../../selection-theorems-and-social-evolution/natural-selection-fisher-s-theorem-and-the-price/mean-fitness-pos.md)
- [Haploid selection preserves total frequency one](../../selection-theorems-and-social-evolution/natural-selection-fisher-s-theorem-and-the-price/sum-select.md)

## Proof sketch

This argument is the page's own. Since the $w_i$ are positive and $z^*$ is a probability vector,
$\bar w^* > 0$ and $y^*$ sums to $1$. Since $z_1^* = (1 - m)x_1^*$, the frequency of $AB$ after selection is
$y_1^* = (1 - m)w_1x_1^*/\bar w^* = \lambda x_1^*$, so $\lambda > 1$ when $y_1^* > x_1^*$. When $r = 0$, the
[classical form of the recombination recursion](../../linkage-and-recombination/linkage-disequilibrium-and-haldane-s-map-functio/recombine-eq-sub.md)
gives $x^* = y^*$ at the equilibrium, so $\lambda = 1$.

## Remarks

Kirkpatrick and Barton state the rule in words: an inversion whose fitness is determined only by the alleles
it carries, and which captures a haplotype whose frequency recombination decreases, is favored (Figure 1,
p. 420), and its rate of spread equals the rate at which recombination decreases the frequency of the
captured haplotype before the inversion appears, the inversion being neutral, $\lambda = 1$, when the loci are
completely linked (p. 422). They state that the rule "applies regardless of whether mating is random, whether
mutation or other forces are acting, or whether selection is during the haploid or the diploid phase"
(p. 420). They derive the factor $(1 - m)W_I/\bar W$, the first equality of their (1), for two haploid loci
with multiplicative effects, and its extension (2) to more loci, with selection coefficients that may differ
between loci (p. 421). The statement does not assert that an equilibrium at which recombination decreases the frequency of $AB$ exists, nor what
happens to the inversion after it has become common.

With $s_A = s_B = s$, weak selection ($s \ll 1$), migration weak relative to selection ($m \ll s$) and
recombination strong relative to migration ($m \ll r$), Kirkpatrick and Barton approximate
$\lambda \approx 1 + m$, (1), and they give approximate factors for more loci, (2), partial linkage, (3), and
diploid selection, (4) (pp. 421–424). These approximations are not part of the statement above.

## Expansion

Derived here; no cited source states the following.

- With $D = y_1y_4 - y_2y_3$ the [linkage disequilibrium](../../linkage-and-recombination/linkage-disequilibrium-and-haldane-s-map-functio/linkage-diseq.md)
  after selection and $D^*$ its value at $x^*$, $\lambda = 1 + rD^*/x_1^*$: the classical form of the recombination
  recursion gives $x_1^* = y_1^* - rD^*$, and $y_1^* = \lambda x_1^*$. So recombination decreases the frequency of
  $AB$ exactly when $rD^* > 0$.
- In this model migration and selection multiply the frequencies of $AB$ and of the inversion by the same
  factor $\lambda$; recombination then returns $AB$ from $y_1^* = \lambda x_1^*$ to $x_1^*$, a decrease of $rD^*$,
  that is $\lambda - 1$ in units of the zygote frequency $x_1^*$ (the scale of Kirkpatrick and Barton's
  Figure 1), and leaves the inversion unchanged.
- Conversely, $\lambda > 1$ only when $rD^* > 0$; $\lambda < 1$ exactly when $rD^* < 0$, and $\lambda = 1$ exactly
  when $rD^* = 0$. For $r > 0$ the sign of $\lambda - 1$ is the sign of $D^*$.
- The identity for $\lambda$, its proof and the signs above use only the positivity of the viabilities, so
  they hold for any viabilities $w_1, w_2, w_3, w_4 > 0$.

## Sources

- M. Kirkpatrick and N. Barton, "Chromosome inversions, local adaptation and speciation", *Genetics* 173 (2006), 419–434, <https://doi.org/10.1534/genetics.105.047985>: p. 420, Figure 1 and the rule stated beside it, for an inversion whose fitness is determined only by the alleles it carries, with no additional selection in heterokaryotypes (the order migration, selection, recombination is that of Figure 1); p. 421, "Two haploid loci with multiplicative effects" (one-way migration of the alternative alleles at rate $m$, random mating, an inversion that captures the locally adapted alleles at both loci and completely suppresses recombination in heterokaryotypes, migration that decreases its frequency by a proportion $m$ and selection that multiplies it by its relative fitness) the first equality of (1), and its extension (2) to loci whose selection coefficients differ; p. 422, "Effects of linkage" (the rate of spread equals the rate at which recombination decreases the frequency of the captured haplotype, and $\lambda = 1$ when the loci are completely linked, $r = 0$). Read in the scanned published version at Europe PMC (PMC1461441).

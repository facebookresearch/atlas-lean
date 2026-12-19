# Reduction of two-locus linkage disequilibrium to order $s$ under weak selection

Consider a randomly mating monoecious population with discrete, nonoverlapping generations and two loci, with
alleles $A^{(1)}_{i_1}$, $1 \le i_1 \le M_1$, at the first and $A^{(2)}_{i_2}$, $1 \le i_2 \le M_2$, at the second.
Let $p_i$ be the frequency of the gamete $i = (i_1, i_2)$ when the gametes are formed, let $\mathbf p$ be the
vector of these frequencies, and let $p^{(1)}_{i_1} = \sum_{i_2} p_{(i_1, i_2)}$ and
$p^{(2)}_{i_2} = \sum_{i_1} p_{(i_1, i_2)}$ be the allele frequencies at the
[first](../../linkage-disequilibrium-and-haldane-s-map-functio/allele-freq-fst-2.md) and the
[second](../../linkage-disequilibrium-and-haldane-s-map-functio/allele-freq-snd-2.md) locus. The fitness
$W_{ij}(\mathbf p, t)$ of the genotype $ij$ in generation $t$ lies between two positive constants and is
continuously differentiable in $\mathbf p$; put $W_i = \sum_j W_{ij} p_j$, and let $\bar W = \sum_{i,j} W_{ij} p_i p_j$
be the [diploid mean fitness](diploid-mean-fitness.md), with the gametes in place of alleles.
With recombination frequency $c$ between the two loci, $0 < c < 1$, and $\gamma = 1 - c$, the gametic frequencies
$p_i'$ of generation $t + 1$ satisfy

$$p_i' - p_i = \bar W^{-1} p_i (W_i - \bar W) - D_i, \qquad
D_i = \bar W^{-1} c \sum_j \bigl(W_{ij}\, p_i p_j - W_{i_1 j_2, j_1 i_2}\, p_{i_1 j_2}\, p_{j_1 i_2}\bigr),$$

where $i_1 j_2$ is the gamete that carries $A^{(1)}_{i_1}$ and $A^{(2)}_{j_2}$. Let

$$r(\mathbf p, t) = \frac{\max_{i,j} W_{ij}(\mathbf p, t) - \min_{i,j} W_{ij}(\mathbf p, t)}{\min_{i,j} W_{ij}(\mathbf p, t)},
\qquad s = \sup_{\mathbf p, t} r(\mathbf p, t),$$

be the selection intensity, and let $d_i = p_i - p^{(1)}_{i_1} p^{(2)}_{i_2}$ be the
[linkage disequilibria](../../linkage-disequilibrium-and-haldane-s-map-functio/linkage-diseq-2.md), with $d_i(t)$
their values in generation $t$ and $d_i'$ those in generation $t + 1$. The page assumes that the bounds are the same
for every choice of the fitnesses: there are $0 < m \le M$ with $m \le W_{ij}(\mathbf p, t) \le M$ for every $i$, $j$,
$\mathbf p$ and $t$. Then there are constants $\rho_i$, independent of $\mathbf p$, $t$ and $s$, such that for every
such choice of the fitnesses, every $\mathbf p$ and every $t$,

$$|d_i' - \gamma\, d_i| \le \rho_i\, s.$$

Consequently, for every such choice of the fitnesses and $t = 0, 1, 2, \dots$,

$$|d_i(t)| \le |d_i(0)|\, \gamma^t + s \rho_i \left(\frac{1 - \gamma^t}{1 - \gamma}\right)
\le |d_i(0)|\, \gamma^t + \frac{s \rho_i}{1 - \gamma}.$$

## Depends on

- [Pairwise linkage disequilibria of two multi-allelic loci](../../linkage-disequilibrium-and-haldane-s-map-functio/linkage-diseq-2.md)
- [Allele frequency at the first of two multi-allelic loci](../../linkage-disequilibrium-and-haldane-s-map-functio/allele-freq-fst-2.md)
- [Allele frequency at the second of two multi-allelic loci](../../linkage-disequilibrium-and-haldane-s-map-functio/allele-freq-snd-2.md)
- [Diploid mean fitness under Hardy–Weinberg proportions](diploid-mean-fitness.md)

## Proof depends on

- [One generation of recombination multiplies each multi-allelic disequilibrium by $1 - r$](../../linkage-disequilibrium-and-haldane-s-map-functio/linkage-diseq-recombine-2.md)
- [Positivity of diploid mean fitness](diploid-mean-fitness-pos.md)
- [Disequilibria sum to zero over the second-locus alleles](../../linkage-disequilibrium-and-haldane-s-map-functio/sum-linkage-diseq-snd.md)
- [Disequilibria sum to zero over the first-locus alleles](../../linkage-disequilibrium-and-haldane-s-map-functio/sum-linkage-diseq-fst.md)

## Proof sketch

Nagylaki's proof, written out for two loci, except for the bound on the allele-frequency changes, which is the
page's own calculation. For two loci the only proper subset of the loci that contains the first locus is the
first locus itself, so his sums over such subsets have one term, with weight $c$. Put
$q_i = p^{(1)}_{i_1} p^{(2)}_{i_2}$, so that $d_i = p_i - q_i$, (18), and let $w_{ij} = W_{ij} - \bar W$, (6a), be
the fitness perturbation. Since the fitnesses are positive, so is $\bar W$
([positivity of diploid mean fitness](diploid-mean-fitness-pos.md)), and by (21) every ratio $W_{ij}/\bar W$ lies
within $r(\mathbf p, t) \le s$ of $1$, that is, $|w_{ij}|/\bar W \le s$. Below, $O(s)$ stands for a term at most
$s$ times a constant. Nagylaki takes the constants of his order estimates to be the same for all gametic
frequencies and generations (p. 633), and the constants $\rho_i$ also not to vary with $s$, (34c) and (35b). In the
estimates below the constants do not change with $\mathbf p$, $t$ or $s$ either. Nagylaki does not say whether his
constants may change with the fitnesses; that they are the same for every choice of the fitnesses within the common
bounds is the page's reading, which its statement assumes and which these estimates satisfy.

Writing $W_{ij} = \bar W + w_{ij}$ in $D_i$, and using $\sum_j p_j = 1$ and
$\sum_j p_{i_1 j_2}\, p_{j_1 i_2} = q_i$, splits $D_i$ into the neutral term $c\,(p_i - q_i) = c\, d_i$ and the
remainder

$$c\, \bar W^{-1} \sum_j \bigl(w_{ij}\, p_i p_j - w_{i_1 j_2, j_1 i_2}\, p_{i_1 j_2}\, p_{j_1 i_2}\bigr),$$

in which each product of two frequencies is multiplied by a ratio $w/\bar W$ of absolute value at most $s$, so
that the remainder is $O(s)$; this is (32) for two loci. In the same way the selection term
$\bar W^{-1} p_i (W_i - \bar W) = p_i \sum_j (w_{ij}/\bar W)\, p_j$ of the recursion is $O(s)$, so
$\Delta p_i = -c\, d_i + O(s)$.

For the marginals, Nagylaki obtains (24) from his allele-frequency recursion (15) and (22) (p. 633). The page uses
its own calculation instead, which needs no symmetry $W_{ij} = W_{ji}$ of the fitnesses: sum the recursion over the
gametes that carry a given allele. Summed over $i_2$ with $i_1$ fixed, the neutral terms $c\, d_i$ cancel, since
the disequilibria of $A^{(1)}_{i_1}$ sum to zero over the alleles at the second locus, (19)
([disequilibria sum to zero over the second-locus alleles](../../linkage-disequilibrium-and-haldane-s-map-functio/sum-linkage-diseq-snd.md)).
What remains of $\Delta p^{(1)}_{i_1}$, the summed selection terms and remainders, is a sum of products of two
frequencies, each multiplied by a ratio $w/\bar W$, so it is $O(s)$. Summed over $i_1$ with $i_2$ fixed, the same
holds for $\Delta p^{(2)}_{i_2}$, since the disequilibria of $A^{(2)}_{i_2}$ sum to zero over the alleles at the
first locus, (19)
([disequilibria sum to zero over the first-locus alleles](../../linkage-disequilibrium-and-haldane-s-map-functio/sum-linkage-diseq-fst.md)).
So both allele frequencies change by $O(s)$, which is Nagylaki's (24), and so does their product $q_i$.

Hence $\Delta d_i = \Delta p_i - \Delta q_i = -c\, d_i + O(s)$, (30)–(32), that is,
$|d_i' - \gamma\, d_i| \le \rho_i s$ for constants $\rho_i$ as in the statement, which Nagylaki writes as
$d_i' = \gamma\, d_i + s f_i(\mathbf p, t)$ with $|f_i(\mathbf p, t)| \le \rho_i$, (34)–(35). Iterating gives

$$d_i(t) = d_i(0)\, \gamma^t + s \sum_{\tau=0}^{t-1} \gamma^\tau f_i[\mathbf p(t - \tau - 1), t - \tau - 1],$$

(42), where the sum is empty for $t = 0$, and taking absolute values and summing the geometric series gives the
bound, (43).

## Remarks

The source's claims beyond the statement above. Nagylaki calls selection weak when $s$ is much smaller than the
smallest recombination frequency between two of the loci, which for two loci is $c$ (p. 633).

## Background

- [Diploid two-locus viability selection followed by meiosis](two-locus-viability-selection-with-recombination.md)
- [A uniform weak-selection bound on two-locus linkage disequilibrium](two-locus-ld-contraction-under-weak-selection.md)

## Sources

- T. Nagylaki, "The evolution of multilocus systems under weak selection", *Genetics* 134 (1993), 627–647,
  <https://doi.org/10.1093/genetics/134.2.627>, read in the scan of the printed article that Europe PMC serves as a
  PDF for PubMed Central record PMC1205503, <https://europepmc.org/articles/PMC1205503?pdf=render>: the model, set
  up for any number of loci and taken here for
  two, with its hypotheses on the fitnesses, the deviations (6) and the recursion (11), p. 629; the allele-frequency
  recursion (15), the linkage disequilibria (16)–(19), the selection intensity (20), its bounds (21), the order
  symbols (22) and (24) and the meaning of weak selection, p. 633; the recursion (30)–(35) for the linkage
  disequilibria, p. 634; and the iterate (42) and the bound (43), p. 635.

# Reduction of two-locus linkage disequilibrium to order $s$ under weak selection

Consider a monoecious population that mates at random, with discrete, nonoverlapping generations, and two loci, with
alleles $A^{(1)}_{i_1}$, $1 \le i_1 \le M_1$, at the first and $A^{(2)}_{i_2}$, $1 \le i_2 \le M_2$, at the second.
Let $p_i$ be the frequency of the gamete $i = (i_1, i_2)$ immediately after gametogenesis, let $\mathbf p$ be the
vector of these frequencies, and let $p^{(1)}_{i_1} = \sum_{i_2} p_{(i_1, i_2)}$ and
$p^{(2)}_{i_2} = \sum_{i_1} p_{(i_1, i_2)}$ be the allele frequencies at the
[first](../../linkage-disequilibrium-and-haldane-s-map-functio/allele-freq-fst-2.md) and the
[second](../../linkage-disequilibrium-and-haldane-s-map-functio/allele-freq-snd-2.md) locus. The fitness
$W_{ij}(\mathbf p, t)$ of the genotype $ij$ in generation $t$ is bounded away from $0$ and $\infty$ and continuously
differentiable with respect to $\mathbf p$; put $W_i = \sum_j W_{ij} p_j$ and $\bar W = \sum_{i,j} W_{ij} p_i p_j$.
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

## Proof depends on

- [One generation of recombination multiplies each multi-allelic disequilibrium by $1 - r$](../../linkage-disequilibrium-and-haldane-s-map-functio/linkage-diseq-recombine-2.md)

## Proof sketch

Nagylaki's proof. The bound $|W_{ij}/\bar W - 1| \le r(\mathbf p, t) \le s$, (21b), gives
$w_{ij} = W_{ij} - \bar W = O(s)$, (22), and with the allele-frequency recursion
$\bar W \Delta p^{(k)}_{i_k} = p^{(k)}_{i_k} w^{(k)}_{i_k}$, (15), the allele frequencies change by $O(s)$, (24); so
$\Delta d_i = \Delta p_i + O(s) = -D_i + O(s)$, (30)–(31). Expanding $D_i$ with (11b), (22), (16) and (17) gives
$D_i = \sum_I c_I (d_i - d^{(I)}_{i_I} d^{(J)}_{i_J} - d^{(I)}_{i_I} q^{(J)}_{i_J} - d^{(J)}_{i_J} q^{(I)}_{i_I}) + O(s)$,
(33), and substituting (33) into (31) gives the recursion (34). For two loci the single-locus disequilibria
$d^{(k)}_{i_k}$ are $0$ by (17), so (34d) gives $g = 0$ and the recursion reduces to
$d_i' = \gamma d_i + s f_i(\mathbf p, t)$ with $|f_i| \le \rho_i$, (35). Iterating gives
$d_i(t) = d_i(0)\gamma^t + s\sum_{\tau=0}^{t-1} \gamma^\tau f_i[\mathbf p(t - \tau - 1), t - \tau - 1]$, (42), and
taking absolute values gives the bound, (43).

## Remarks

Nagylaki states the model for any number $n$ of multiallelic loci and an arbitrary linkage map, dominance and
epistasis (p. 629); if there are fertility differences, the fertility of each mating can be expressed as the product
of factors corresponding to the genotypes involved. He writes: "We assume that $W_{ij}(\mathbf p, t)$ is bounded away
from $0$ and $\infty$ and is continuously differentiable with respect to $\mathbf p$ for every $i$ and $j$. Since this
paper concerns weak selection, exclusion of lethality and sterility is not an additional restriction." (p. 629). The
page adds that the bounds are the same for every choice of the fitnesses. The recursion displayed above is his (11)
for $n = 2$. His $\gamma_N = 1 - c_{\text{tot}}$, (34b), with $c_{\text{tot}} = \sum_I c_I$, (7), is the probability
that there is no recombination among the loci, and for a pair of loci $1 - \gamma_R$ is the recombination frequency
between them, (36); he writes "Note that $0 < \gamma_N < 1$." (p. 634). He gives the two-locus result as
$d^{(R)\prime}_{i_R} = \gamma_R d^{(R)}_{i_R} + s f^{(R)}_{i_R}(\mathbf p, t)$, (35a), the two-locus case of (34a), in
which (34d) gives $g = 0$, where $|f^{(R)}_{i_R}(\mathbf p, t)| \le \rho^{(R)}_{i_R}$, (35b), "for some constant
$\rho^{(R)}_{i_R}$ independent of $\mathbf p$, $t$, and $s$"; of (34a) he adds that "$f_i(\mathbf p, t)$ is
independent of $t$ if the genotypic fitnesses are independent of $t$", (34c) (p. 634). He bounds
$|w_{ij}(\mathbf p, t)|/\bar W(\mathbf p, t) \le r(\mathbf p, t) \le s$ "for every $i$ and $j$", (21a), concludes
"$w_{ij}(\mathbf p, t) = O(s)$ as $s \to 0$", (22), and adds: "Here and below, unless indicated otherwise, all order
symbols are uniform in $\mathbf p$ and $t$." (p. 633). Weak selection means $s \ll c_{\min}$, the smallest two-locus
recombination frequency (p. 633). In his discussion he notes that, having fixed the number of loci, he did not
determine the dependence of his bounds and estimates on $n$ (p. 646). For constant fitnesses, $s$ is
$(\max_{i,j} W_{ij} - \min_{i,j} W_{ij})/\min_{i,j} W_{ij}$, (23).

For any number of loci, Nagylaki proves by induction from this two-locus case that every multilocus disequilibrium
$d^{(R)}_{i_R}$ among the loci of a set $R$ satisfies
$|d^{(R)}_{i_R}(t)| \le \alpha^{(R)}_{i_R} \lambda_R^t + \beta^{(R)}_{i_R} s$, (37), "where $\alpha^{(R)}_{i_R}$ and
$\beta^{(R)}_{i_R}$ denote constants independent of $s$ and $t$" and $\lambda_R$ is the complement of the smallest
two-locus recombination frequency in $R$; if the population is initially in linkage equilibrium, all the
$\alpha^{(R)}_{i_R}$ are $0$ (p. 634). For two loci, "$\lambda_R = \gamma_R$, so (43) establishes (37)" (p. 635). From
(37) he concludes "$d_i(t) = O(s)$, $t \ge t_1 \sim (\ln s)/\ln \lambda_N$, as $s \to 0$", (39), where $t_1$ is the
shortest time such that $\alpha^{(N)} \lambda_N^{t_1} \le s$; with no selection, $s = 0$, (37) establishes global
convergence to linkage equilibrium at a rate no slower than $\lambda_N^t$ (p. 634).

## Background

- [Diploid two-locus viability selection followed by meiosis](two-locus-viability-selection-with-recombination.md)
- [A uniform weak-selection bound on two-locus linkage disequilibrium](two-locus-ld-contraction-under-weak-selection.md)

## Sources

- T. Nagylaki, "The evolution of multilocus systems under weak selection", *Genetics* 134 (1993), 627–647,
  <https://doi.org/10.1093/genetics/134.2.627>, read in the scan at
  <https://pmc.ncbi.nlm.nih.gov/articles/PMC1205503/>: section "Formulation", pp. 629 and 633–634, the model, its
  hypotheses on the fitnesses and the recursion (11), the allele-frequency recursion (15), the linkage disequilibria
  (17)–(18), the selection intensity (20)–(23), the order symbols (22) and "Weak selection will mean
  $s \ll c_{\min}$", and the recursion (30)–(35) for the linkage disequilibria; section "Reduction of the linkage
  disequilibria", pp. 634–635, the bound (37) and its constants, the time $t_1$ and (39), and the two-locus case
  (42)–(43); section "Discussion", p. 646, on the dependence of the bounds on the number of loci.

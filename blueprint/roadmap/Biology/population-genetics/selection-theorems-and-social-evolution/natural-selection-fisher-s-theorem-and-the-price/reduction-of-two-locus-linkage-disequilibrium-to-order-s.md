# Reduction of two-locus linkage disequilibrium to order $s$ under weak selection

Consider a monoecious population that mates at random, with discrete, nonoverlapping generations, and two loci, with
alleles $A^{(1)}_{i_1}$, $1 \le i_1 \le M_1$, at the first and $A^{(2)}_{i_2}$, $1 \le i_2 \le M_2$, at the second.
Let $p_i$ be the frequency of the gamete $i = (i_1, i_2)$ immediately after gametogenesis, let $\mathbf p$ be the vector
of these frequencies, and let $p^{(1)}_{i_1} = \sum_{i_2} p_{(i_1, i_2)}$ and $p^{(2)}_{i_2} = \sum_{i_1} p_{(i_1, i_2)}$
be the allele frequencies. The fitness $W_{ij}(\mathbf p, t)$ of the genotype $ij$ in generation $t$ is bounded away
from $0$ and $\infty$ and continuously differentiable with respect to $\mathbf p$; put
$W_i = \sum_j W_{ij} p_j$ and $\bar W = \sum_{i,j} W_{ij} p_i p_j$. With recombination frequency $c$ between the two
loci, $0 < c < 1$, and $\gamma = 1 - c$, the gametic frequencies $p_i'$ of generation $t + 1$ satisfy

$$p_i' - p_i = \bar W^{-1} p_i (W_i - \bar W) - D_i, \qquad
D_i = \bar W^{-1} c \sum_j \bigl(W_{ij}\, p_i p_j - W_{i_1 j_2, j_1 i_2}\, p_{i_1 j_2}\, p_{j_1 i_2}\bigr),$$

where $i_1 j_2$ is the gamete that carries $A^{(1)}_{i_1}$ and $A^{(2)}_{j_2}$. Let

$$r(\mathbf p, t) = \frac{\max_{i,j} W_{ij}(\mathbf p, t) - \min_{i,j} W_{ij}(\mathbf p, t)}{\min_{i,j} W_{ij}(\mathbf p, t)},
\qquad s = \sup_{\mathbf p, t} r(\mathbf p, t),$$

be the selection intensity, and let $d_i = p_i - p^{(1)}_{i_1} p^{(2)}_{i_2}$ be the linkage disequilibria, with
$d_i(t)$ their values in generation $t$ and $d_i'$ those in generation $t + 1$. Then

$$d_i' = \gamma\, d_i + s f_i(\mathbf p, t), \qquad |f_i(\mathbf p, t)| \le \rho_i,$$

for some constants $\rho_i$ independent of $\mathbf p$, $t$ and $s$, and $f_i(\mathbf p, t)$ is independent of $t$ if
the genotypic fitnesses are independent of $t$. Consequently, for
$t = 0, 1, 2, \dots$,

$$|d_i(t)| \le |d_i(0)|\, \gamma^t + s \rho_i \left(\frac{1 - \gamma^t}{1 - \gamma}\right)
\le |d_i(0)|\, \gamma^t + \frac{s \rho_i}{1 - \gamma}.$$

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
of factors corresponding to the genotypes involved. The recursion displayed above is his (11) for $n = 2$. His
$\gamma_N = 1 - c_{\text{tot}}$, (34b), with $c_{\text{tot}} = \sum_I c_I$, (7), is the probability that there is no
recombination among the loci, and for a pair of loci $1 - \gamma_R$ is the recombination frequency between them, (36);
he writes "Note that $0 < \gamma_N < 1$." (p. 634). Weak selection means $s \ll c_{\min}$, the smallest two-locus
recombination frequency, and all his order symbols are uniform in $\mathbf p$ and $t$ (p. 633); his constants $\rho_i$
are "independent of $p$, $t$, and $s$", (34c) and (35b) (p. 634). Nagylaki does not say whether the constants $\rho_i$
may depend on the fitnesses $W_{ij}$. In his discussion he notes that, having fixed the number of loci, he did not
determine the dependence of his bounds and estimates on $n$ (p. 646). For constant fitnesses, $s$ is
$(\max_{i,j} W_{ij} - \min_{i,j} W_{ij})/\min_{i,j} W_{ij}$, (23).

For any number of loci, Nagylaki proves by induction from this two-locus case that every multilocus disequilibrium
$d^{(R)}_{i_R}$ among the loci of a set $R$ satisfies $|d^{(R)}_{i_R}(t)| \le \alpha^{(R)}_{i_R} \lambda_R^t +
\beta^{(R)}_{i_R} s$, (37), with constants $\alpha^{(R)}_{i_R}$ and $\beta^{(R)}_{i_R}$ independent of $s$ and $t$,
and $\lambda_R$ the complement of the smallest two-locus recombination frequency in $R$; for two loci, $\lambda_R =
\gamma_R$, so (43) establishes (37). Hence $d_i(t) = O(s)$ for $t \ge t_1 \sim (\ln s)/\ln \lambda_N$ as $s \to 0$,
where $t_1$ is the shortest time such that $\alpha^{(N)} \lambda_N^{t_1} \le s$, (39); with no selection, $s = 0$,
(37) gives global convergence to linkage equilibrium at a rate no slower than $\lambda_N^t$ (p. 634).

## Background

- [Diploid two-locus viability selection followed by meiosis](two-locus-viability-selection-with-recombination.md)
- [A uniform weak-selection bound on two-locus linkage disequilibrium](two-locus-ld-contraction-under-weak-selection.md)
- [One generation of recombination multiplies each multi-allelic disequilibrium by $1 - r$](../../linkage-disequilibrium-and-haldane-s-map-functio/linkage-diseq-recombine-2.md)

## Sources

- T. Nagylaki, "The evolution of multilocus systems under weak selection", *Genetics* 134 (1993), 627–647,
  <https://doi.org/10.1093/genetics/134.2.627>, read in the scan at <https://pmc.ncbi.nlm.nih.gov/articles/PMC1205503/>:
  section "Formulation", pp. 629 and 633–634, the model and the recursion (11), the allele-frequency recursion (15),
  the linkage disequilibria (17)–(18), the selection intensity (20)–(23) and "Weak selection will mean
  $s \ll c_{\min}$", and the recursion (30)–(35) for the linkage disequilibria; section "Reduction of the linkage
  disequilibria", pp. 634–635, the bound (37), the time $t_1$ and (39), and the two-locus case (42)–(43); section
  "Discussion", p. 646, on the dependence of the bounds on the number of loci.

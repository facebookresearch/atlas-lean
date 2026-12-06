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
$d_i(t)$ their values in generation $t$ and $d_i'$ those in generation $t + 1$. Then there are constants $\rho_i$,
independent of $\mathbf p$, $t$ and $s$, each the same for every choice of the fitnesses $W_{ij}$ that satisfies these
hypotheses (the page's reading of Nagylaki's "independent of $p$, $t$, and $s$"; see the expansion), such that

$$d_i' = \gamma\, d_i + s f_i(\mathbf p, t), \qquad |f_i(\mathbf p, t)| \le \rho_i,$$

and $f_i(\mathbf p, t)$ is independent of $t$ if the genotypic fitnesses are independent of $t$. Consequently, for
$t = 0, 1, 2, \dots$,

$$|d_i(t)| \le |d_i(0)|\, \gamma^t + s \rho_i \left(\frac{1 - \gamma^t}{1 - \gamma}\right)
\le |d_i(0)|\, \gamma^t + \frac{s \rho_i}{1 - \gamma}.$$

## Proof sketch

Nagylaki's proof. The bound $|W_{ij}/\bar W - 1| \le r(\mathbf p, t) \le s$, (21b), gives
$w_{ij} = W_{ij} - \bar W = O(s)$, (22), and with the allele-frequency recursion
$\bar W \Delta p^{(k)}_{i_k} = p^{(k)}_{i_k} w^{(k)}_{i_k}$, (15), the allele frequencies change by $O(s)$, (24); so
$\Delta d_i = \Delta p_i + O(s) = -D_i + O(s)$, (30)–(31). Expanding $D_i$ with (11b), (22), (16) and (17) gives
$D_i = \sum_I c_I (d_i - d^{(I)}_{i_I} d^{(J)}_{i_J} - d^{(I)}_{i_I} q^{(J)}_{i_J} - d^{(J)}_{i_J} q^{(I)}_{i_I}) + O(s)$,
(33), where for two loci the only term is $I = \{1\}$, $J = \{2\}$, $c_I = c$, and the single-locus disequilibria
$d^{(1)}_{i_1}$, $d^{(2)}_{i_2}$ are $0$. Hence $d_i' = \gamma d_i + s f_i(\mathbf p, t)$ with $f_i$ bounded, (34) and
(35). Iterating gives
$d_i(t) = d_i(0)\gamma^t + s\sum_{\tau=0}^{t-1} \gamma^\tau f_i[\mathbf p(t - \tau - 1), t - \tau - 1]$, (42), and
taking absolute values gives the bound, (43).

## Remarks

Nagylaki states the model for any number $n$ of multiallelic loci and an arbitrary linkage map, dominance and
epistasis (p. 629); if there are fertility differences, the fertility of each mating can be expressed as the product
of factors corresponding to the genotypes involved. The recursion displayed above is his (11) for $n = 2$. His
$\gamma_N = 1 - c_{\text{tot}}$, (34b), with $c_{\text{tot}} = \sum_I c_I$, (7), is the probability that there is no
recombination among the loci, and for a pair of loci $1 - \gamma_R$ is the recombination frequency between them,
(36); he notes that $0 < \gamma_N < 1$ (p. 634). Weak selection means $s \ll c_{\min}$, the smallest two-locus recombination
frequency, and all his order symbols are uniform in $\mathbf p$ and $t$ (p. 633); his constants $\rho_i$ are
"independent of $p$, $t$, and $s$", (34c) and (35b) (p. 634). In his discussion he notes that, having fixed the
number of loci, he did not determine the dependence of his bounds and estimates on $n$ (p. 646). For constant fitnesses, $s$ is
$(\max_{i,j} W_{ij} - \min_{i,j} W_{ij})/\min_{i,j} W_{ij}$, (23).

For any number of loci, Nagylaki proves by induction from this two-locus case that every multilocus disequilibrium
$d^{(R)}_{i_R}$ among the loci of a set $R$ satisfies $|d^{(R)}_{i_R}(t)| \le \alpha^{(R)}_{i_R} \lambda_R^t
+ \beta^{(R)}_{i_R} s$, (37), with constants $\alpha^{(R)}_{i_R}$ and $\beta^{(R)}_{i_R}$ independent of $s$ and $t$,
and $\lambda_R$ the complement of the smallest two-locus recombination frequency in $R$; for two loci,
$\lambda_R = \gamma_R$, so (43) is (37). Hence $d_i(t) = O(s)$ for $t \ge t_1 \sim (\ln s)/\ln \lambda_N$ as
$s \to 0$, where $t_1$ is the shortest time such that $\alpha^{(N)} \lambda_N^{t_1} \le s$, (39); with no selection,
$s = 0$, (37) gives global convergence to linkage equilibrium at a rate no slower than $\lambda_N^t$ (p. 634).

## Expansion

The following are derived here, not stated in the sources.

- This bullet proves the page's reading of Nagylaki's constants: they can be taken equal to $\rho_i = 3 + 2c$, for
  every fitness scheme that satisfies the hypotheses, every $\mathbf p$ and every $t$. Put $q_i = p^{(1)}_{i_1} p^{(2)}_{i_2}$ and $\omega_{ij} = W_{ij}/\bar W$, so that
  $|\omega_{ij} - 1| \le s$ by (21b). Since $\sum_j p_j = 1$ and $\sum_j p_{i_1 j_2} p_{j_1 i_2} = q_i$, the recursion
  reads $p_i' = (1 - c)p_i + c q_i + E_i$ with
  $E_i = p_i \sum_j (\omega_{ij} - 1) p_j - c \sum_j \bigl[(\omega_{ij} - 1) p_i p_j -
  (\omega_{i_1 j_2, j_1 i_2} - 1) p_{i_1 j_2} p_{j_1 i_2}\bigr]$, so $|E_i| \le s\bigl((1 + c)p_i + c q_i\bigr)
  \le (1 + 2c)s$. By (15), (6c) and (21a), $|\Delta p^{(k)}_{i_k}| \le s\, p^{(k)}_{i_k}$, so
  $|p^{(1)\prime}_{i_1} p^{(2)\prime}_{i_2} - q_i| \le s\, p^{(1)}_{i_1}\bigl(p^{(2)\prime}_{i_2} + p^{(2)}_{i_2}\bigr)
  \le 2s$. Subtracting, $d_i' - (1 - c) d_i = E_i - (p^{(1)\prime}_{i_1} p^{(2)\prime}_{i_2} - q_i)$, whose absolute
  value is at most $(3 + 2c)s$; iterating gives
  $|d_i(t)| \le |d_i(0)|(1 - c)^t + (3 + 2c)s\bigl(1 - (1 - c)^t\bigr)/c$.
- The uniformity in the fitnesses is the page's reading of (34c) and (35b), which say only "independent of $p$, $t$,
  and $s$"; the first bullet proves it, and it is what gives the bound content: for a single fitness scheme with $s > 0$,
  $|d_i| \le 1$ and $|d_i'| \le 1$ give $|f_i(\mathbf p, t)| \le (1 + \gamma)/s < 2/s$ for all $\mathbf p$ and $t$.
- For $s = 0$ the recursion is $d_i' = (1 - c) d_i$, the
  [multi-allelic disequilibrium identity under recombination](../../linkage-disequilibrium-and-haldane-s-map-functio/linkage-diseq-recombine-2.md)
  with $r = c$, whose iterate is the
  [multi-allelic disequilibrium after $t$ generations](../../linkage-disequilibrium-and-haldane-s-map-functio/linkage-diseq-iterate-2.md).
- For two alleles at each locus, gametes ordered $AB, Ab, aB, ab$ with frequencies $x_1, \dots, x_4$, and constant
  positive viabilities with $W_{ij} = W_{ji}$ and $W_{14} = W_{23}$, the recursion is the
  [diploid two-locus viability-selection and meiosis map](two-locus-viability-selection-with-recombination.md) with
  $r = c$: for each gamete $i$, the terms of $D_i$ cancel by symmetry except the one in which $j$ is the
  complementary gamete, which is $e_i\,c\,W_{14}(x_1 x_4 - x_2 x_3)/\bar W$ with $e = (1, -1, -1, 1)$. There
  $d_{AB} = x_1 - p_A p_B = x_1 x_4 - x_2 x_3 = D$, and viabilities $1 + \varepsilon a_{ij}$ with $|a_{ij}| \le 1$
  and $0 \le \varepsilon < 1$ have $s \le 2\varepsilon/(1 - \varepsilon)$.
  The page [A uniform weak-selection bound on two-locus linkage disequilibrium](two-locus-ld-contraction-under-weak-selection.md)
  records a bound with an explicit constant for that map. With $\rho_i = 3 + 2c$ and $c = r$, the bound here gives
  $|D' - (1 - r)D| \le (3 + 2r) \cdot 2\varepsilon/(1 - \varepsilon) = (6 + 4r)\varepsilon/(1 - \varepsilon)$, which is
  weaker than $6\varepsilon$, and it needs $r > 0$, while that page allows $r = 0$.

## Sources

- T. Nagylaki, "The evolution of multilocus systems under weak selection", *Genetics* 134 (1993), 627–647,
  <https://doi.org/10.1093/genetics/134.2.627>, read in the scan at <https://pmc.ncbi.nlm.nih.gov/articles/PMC1205503/>:
  section "Formulation", pp. 629 and 633–634, the model and the recursion (11), the allele-frequency recursion (15),
  the linkage disequilibria (17)–(18), the selection intensity (20)–(23) and "Weak selection will mean
  $s \ll c_{\min}$", and the recursion (30)–(35) for the linkage disequilibria; section "Reduction of the linkage
  disequilibria", pp. 634–635, the bound (37), the time $t_1$ and (39), and the two-locus case (42)–(43).

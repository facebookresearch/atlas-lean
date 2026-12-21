# Two-locus haploid Wright–Fisher chain with multiplicative selection

Consider a haploid population of $2N$ chromosomes ($N \ge 1$) with two loci $j$ and $k$, separated by a recombination rate
$r_{jk}$, at which the alleles $Q_j, P_j$ and $Q_k, P_k$ segregate. The population is censused immediately after
sampling; let $p_j$, $q_j = 1 - p_j$, $p_k$ and $q_k = 1 - p_k$ be the allele frequencies at a census and

$$D_{jk} = \mathrm{freq}(P_jP_k)\,\mathrm{freq}(Q_jQ_k) - \mathrm{freq}(P_jQ_k)\,\mathrm{freq}(Q_jP_k)$$

its [linkage disequilibrium](../../linkage-disequilibrium-and-haldane-s-map-functio/linkage-diseq.md). After the
census the population undergoes selection, in which $Q_j$ and $P_j$ have the relative fitnesses
$(1 - s_j/2) : (1 + s_j/2)$, $Q_k$ and $P_k$ the relative fitnesses $(1 - s_k/2) : (1 + s_k/2)$, and fitnesses
multiply between the loci, and then random mating and meiosis, which produce haploid propagules. The
propagules' chromosome frequencies are deterministic: they are the frequencies with the allele frequencies and
linkage disequilibrium

$$p_j^* = p_j + \frac{s_jp_jq_j\phi_k + s_k(2 - \phi_j)D_{jk}}{\bar W}, \qquad
p_k^* = p_k + \frac{s_kp_kq_k\phi_j + s_j(2 - \phi_k)D_{jk}}{\bar W},$$

$$D_{jk}^* = \frac{(1 - r_{jk})(1 - s_j^2/4)(1 - s_k^2/4)D_{jk}}{\bar W^2},$$

where $\phi_j = 1 + s_j(p_j - q_j)/2$, $\phi_k = 1 + s_k(p_k - q_k)/2$ and $\bar W = \phi_j\phi_k + s_js_kD_{jk}$ is the
mean fitness, which is positive. From the propagules $2N$ haploid juveniles are sampled with replacement, so that,
given the whole history of censuses so far, the numbers of the four chromosomes $P_jP_k$, $P_jQ_k$, $Q_jP_k$ and
$Q_jQ_k$ at the next census follow the
[multinomial distribution](../../../../Probability/distributions/discrete/multinomial-laws-and-agreement-coupled-labellings/multinomial-distribution/multinomial.md)
of $2N$ throws whose cell probabilities are the chromosome frequencies of the propagules of the latest census. The
two-locus haploid Wright–Fisher chain started at a census $c_0$ is the resulting random sequence of censuses, count
vectors of the four chromosomes with total $2N$, whose first census is $c_0$. The ranges $-2 < s_j, s_k < 2$ and
$0 \le r_{jk} \le 1$ are added here; Barton and Otto call $1 \pm s_j/2$ and $1 \pm s_k/2$ relative fitnesses and
$r_{jk}$ a recombination rate (p. 2356).

## Remarks

The life cycle, the fitnesses, the census and the sampling are those of Barton and Otto's two-locus model, which
assumes either that the population is haploid or that fitnesses in a diploid population are multiplicative within
as well as between loci (Barton and Otto, p. 2356). The formulas for $p_j^*$, $p_k^*$, $D_{jk}^*$ and $\bar W$ are
their (A1), (A2a) and (A2b), with $p_k^*$ obtained from (A2a) by interchanging $j$ and $k$, as they say, and the
terms $\zeta_j$, $\zeta_k$ and $\zeta_{jk}$ for the perturbations caused by sampling left out. They print (A2a) and
(A2b) among three-locus recursions whose other equations, (A2c)–(A2e), follow a modifier of recombination at a
third locus $i$, to linear order in its small effect $\delta r_{j,k|i}$; (A1), (A2a) and (A2b) as printed contain no
term in the modifier, and the page takes them without the modifier's equations. They call these equations exact
and valid for strong selection and strong linkage disequilibrium (p. 2367), and they describe the sampling as
following a multinomial distribution as in the standard Wright–Fisher model (p. 2368). Compare
[A finite haploid selection–recombination Wright–Fisher chain](two-locus-finite-wright-fisher-with-selection-an.md).

With multiplicative fitnesses, selection does not create linkage disequilibrium where none exists initially, so in
an infinite population that starts in linkage equilibrium the disequilibrium stays zero (Barton and Otto, p. 2356,
and Felsenstein, p. 739, both after Maynard Smith 1968). In a finite population, random sampling generates linkage
disequilibrium (Felsenstein, p. 744), and linked loci interfere with each other's response to selection even when
fitnesses are multiplicative over loci (Felsenstein, pp. 744–746); see
[Hill–Robertson interference](hill-robertson-interference.md). Hill and Robertson do selection, recombination and
sampling at the gametic level, never pairing gametes into zygotes: the $2N$ gametes of the next generation are
sampled from a multinomial distribution whose parameters are the gametic frequencies produced by their equations
(4) and (5) (Hill and Robertson, p. 273), which assume additive selective values small enough that terms in the
denominator can be ignored (p. 271).

## Sources

- N. H. Barton and S. P. Otto, "Evolution of recombination due to random drift", *Genetics* 169 (2005),
  2353–2370, <https://doi.org/10.1534/genetics.104.032821>, read in the scan at Europe PMC: p. 2356, "Two-locus
  model" and "Fluctuations around the deterministic trajectory" (the alleles, relative fitnesses, multiplicative
  selection, linkage disequilibrium, life cycle, census and sampling of $2N$ haploid juveniles); p. 2367,
  Appendix A, the census, the haploid life cycle and (A1), (A2a) and (A2b); p. 2368, the multinomial sampling as in
  the standard Wright–Fisher model.
- J. Felsenstein, "The evolutionary advantage of recombination", *Genetics* 78 (1974), 737–756,
  <https://doi.org/10.1093/genetics/78.2.737>, read in the scan at Europe PMC: p. 739, multiplicative fitnesses and
  linkage disequilibrium; pp. 744–746, "The Hill–Robertson effect".
- W. G. Hill and A. Robertson, "The effect of linkage on limits to artificial selection", *Genetical Research* 8
  (1966), 269–294, <https://doi.org/10.1017/S0016672300010156>, read in the publisher's free copy: p. 271,
  equations (4) and (5); p. 273, Section 3, the Monte Carlo simulation procedure.

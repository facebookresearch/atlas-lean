# External local stability matrix of a neutral transmission modifier

Let $A_1, \dots, A_n$ be the haplotypes of a set of loci under selection. A biparental transmission matrix gives,
for all $i, j, k$, the probability $T(i \leftarrow j, k) \ge 0$ that a gamete produced by a parent with haplotypes
$A_j$ and $A_k$ has haplotype $A_i$, with $\sum_i T(i \leftarrow j, k) = 1$ for all $j, k$. The loci are autosomal,
and transmission is symmetric: $T(i \leftarrow j, k) = T(i \leftarrow k, j)$ for all $i, j, k$. Perfect transmission is
$T_{id}(i \leftarrow j, k) = \frac12(\delta_{ij} + \delta_{ik})$, where $\delta$ is the Kronecker delta. The
genotype $A_i/A_j$ has viability $w_{ij} = w_{ji} \ge 0$.

A modifier locus $M$, with alleles $M_a, M_b, \dots$, lies outside the selected haplotype, and $r$ is the
probability of recombination between $M$ and the selected locus $G_1$ nearest to it. Let $z_{ai}$ be the
frequency of the gamete haplotype $M_aA_i$. The modifier has no effect on fitness: the genotype
$M_aA_j/M_bA_k$ has viability $w_{jk}$ for all $a, b$. In that genotype, $T(ai \leftarrow aj \mid bk)$ is the
probability that the haplotype $M_aA_i$ is produced from the haplotype $M_aA_j$ given that no recombination occurs
between $M$ and $G_1$, and $\tilde T(ai \leftarrow ak \mid bj)$ is the probability that $M_aA_i$ is produced from
$M_aA_k$ given that recombination occurs between them. The modifier alleles are perfectly transmitted,
$\sum_i T(ai \leftarrow aj \mid bk) = \sum_i \tilde T(ai \leftarrow aj \mid bk) = 1$ for all $a, b, j, k$, and the
linkage phase between $M$ and the selected loci does not affect their transmission,
$T(ai \leftarrow aj \mid bk) = T(bi \leftarrow bj \mid ak)$ and
$\tilde T(ai \leftarrow aj \mid bk) = \tilde T(bi \leftarrow bj \mid ak)$. With random union of gametes, viability
selection and transmission, the frequencies change from one generation to the next as

$$z'_{bi} = \frac{1}{\bar w}\sum_{c, j, k} z_{bj}z_{ck}w_{jk}\bigl[(1 - r)T(bi \leftarrow bj \mid ck) + r\tilde T(bi \leftarrow bk \mid cj)\bigr], \qquad \bar w = \sum_{b, c, j, k} w_{jk}z_{bj}z_{ck}.$$

At an equilibrium $\hat z$ of this recursion, let $\hat w_i = \sum_{b, j}\hat z_{bj}w_{ij}$ be the
[marginal fitness](../../selection-theorems-and-social-evolution/natural-selection-fisher-s-theorem-and-the-price/marginal-fitness.md)
of $A_i$ and $\hat{\bar w}$ the mean fitness, suppose that $\hat w_i > 0$ for every $i$, and let
$\hat D = \operatorname{diag}(\hat w_1/\hat{\bar w}, \dots, \hat w_n/\hat{\bar w})$. For a modifier allele $M_b$,
present at $\hat z$ or not, let $\Omega_b$ be the $n \times n$ matrix with entries

$$(\Omega_b)_{ij} = \sum_{c, k}\hat z_{ck}\frac{w_{jk}}{\hat w_j}\bigl[(1 - r)T(bi \leftarrow bj \mid ck) + r\tilde T(bi \leftarrow bk \mid cj)\bigr].$$

The external local stability matrix of $\hat z$ for $M_b$ is $\Omega_b\hat D$, with spectral radius
$\rho(\Omega_b\hat D)$, the largest modulus of its eigenvalues. The selection potential of $\hat z$ is
$\hat V = \max_i(\hat w_i)/\hat{\bar w} - 1$.

## Remarks

Altenberg and Feldman note that each $\Omega_b$ is column stochastic and that every equilibrium satisfies
$\hat z_b = \Omega_b\hat D\hat z_b$, where $\hat z_b = (\hat z_{b1}, \dots, \hat z_{bn})$ (their (15)–(17), p. 563).
For a new modifier allele $M_a$ introduced near $\hat z$, with $\epsilon_{ai}$ the frequency of $M_aA_i$, the
recursion linearized in the $\epsilon_{ai}$ is $\epsilon' = \Omega_a\hat D\epsilon$, their (18). If $\hat z$ is locally
stable to perturbations in the frequencies of the haplotypes already present, the new allele increases when
$\rho(\Omega_a\hat D) > 1$, decreases when $\rho(\Omega_a\hat D) < 1$, and cannot change at a geometric rate when
$\rho(\Omega_a\hat D) = 1$; these are the external stability properties of $\hat z$ (p. 563, (19)). Since $\Omega_a$ is
column stochastic, $\rho(\Omega_a\hat D)$ can differ from $1$ only if $\hat D \ne I$, that is, only if the
marginal fitnesses of the selected haplotypes at equilibrium vary (pp. 563–564).

The symmetry of transmission is Altenberg and Feldman's: "For simplicity we restrict our analysis here to
autosomal systems so that there is symmetry in $T$: $T(i \leftarrow j, k) = T(i \leftarrow k, j)$" (p. 560). They
take the diagonal matrix of relative marginal fitnesses to be positive (p. 561, (9)). With no interference
between crossovers in the region between $M$ and $G_1$ and the transmission of the selected haplotype,
$T = \tilde T$ (p. 562). They write the selection potential as $\hat V = L/(1 - L)$, with the genetic load
$L = 1 - \hat{\bar w}/\max_i(\hat w_i)$ (Definition 1, p. 562), and show that with perfect transmission all
haplotypes present at an equilibrium have equal marginal fitnesses (Result 1, p. 562).

## Expansion

Statement prerequisites:

- [Marginal fitness of an allele](../../selection-theorems-and-social-evolution/natural-selection-fisher-s-theorem-and-the-price/marginal-fitness.md)

## Sources

- L. Altenberg and M. W. Feldman, "Selection, generalized transmission and the evolution of modifier genes. I.
  The reduction principle", *Genetics* 117 (1987), 559–572, <https://doi.org/10.1093/genetics/117.3.559>, read
  in the scan of the published article at PubMed Central (PMC1203230): p. 560, (1) and (2) (biparental
  transmission matrices, autosomal symmetry, perfect transmission $T_{id}$, viabilities $w_{ij} = w_{ji}$);
  p. 561, (6) and (9) (mean fitness, marginal fitness, the positive diagonal matrix $D$); p. 562, Result 1 and
  Definition 1, (11) (selection potential), and the general modifier gene model; pp. 562–563, (13) (the recursion,
  with $T$ and $\tilde T$ and the conditions on them); p. 563, (15)–(19) ($\Omega_b$, $\hat w_i$, $\hat D$, the
  equilibrium identity, the linearized recursion and external stability).

# Reduction principle for linear variation in transmission

In the [neutral transmission modifier model](external-stability-matrix-of-a-transmission-modifier.md), let the
modifier locus be absolutely linked to the selected loci, $r = 0$, and let $\hat z$ be an equilibrium, locally
stable to perturbations in the frequencies of the haplotypes present, at which the modifier is fixed for the
allele $M_1$ and every selected haplotype is present, $\hat z_{1k} = \hat v_k > 0$ for all $k$, with marginal
fitnesses $\hat w_i > 0$, $\hat D = \operatorname{diag}(\hat w_i/\hat{\bar w})$ and a nonzero selection potential
$\hat V$. Let $\hat Y_1$ be the matrix with entries
$(\hat Y_1)_{ij} = \sum_k \hat v_k\frac{w_{jk}}{\hat w_j}T(1i \leftarrow 1j \mid 1k)$, so that
$\hat v = \hat Y_1\hat D\hat v$. A new modifier allele $M_2$ produces linear variation in the transmission of the
selected loci if, in the genotypes $M_2/M_1$,

$$T(2i \leftarrow 2j \mid 1k) = (1 - m_{21})\delta_{ji} + m_{21}T(1i \leftarrow 1j \mid 1k), \qquad \tilde T(2i \leftarrow 2k \mid 1j) = (1 - m_{21})\delta_{ki} + m_{21}\tilde T(1i \leftarrow 1k \mid 1j)$$

for all $i, j, k$, for a number $m_{21} \ge 0$ for which these are transmission probabilities. Then
$\Omega_2 = (1 - m_{21})I + m_{21}\hat Y_1$, and

1. if $\Omega_2$ is [irreducible](../../../../Analysis/numerical-analysis/stationary-iterative-methods/irreducible-matrix.md),
   then $\rho(\Omega_2\hat D) > 1$ when $m_{21} < 1$ and $\rho(\Omega_2\hat D) < 1$ when $m_{21} > 1$;
2. if $\Omega_2$ is reducible, then $\rho(\Omega_2\hat D) \ge 1$ when $m_{21} < 1$ and $\rho(\Omega_2\hat D) \le 1$
   when $m_{21} > 1$.

## Remarks

This is Result 3 of Altenberg and Feldman, parts (a) and (b) (p. 565), with their definitions (20)–(26) at
$r = 0$. Here $m_{21}$ is the probability that a selected haplotype is "hit" by the transforming process in
$M_2/M_1$ relative to that in $M_1/M_1$, which the definition scales to $1$; unscaled, the conditions read
$m_{21}/m_{11} < 1$ and $m_{21}/m_{11} > 1$ (pp. 565 and 571). By the external stability criterion, their (19),
a new modifier allele producing linear variation increases (does not decrease) at a geometric rate if it brings
the transmission closer to perfect transmission, and decreases (does not increase) if it takes the transmission
further from it. The result is proven for $r = 0$. Altenberg and Feldman state that it holds also for
sufficiently small positive $r$ when $\hat Y_1$ is irreducible, by the theory of small parameters of Karlin and
McGregor (1972), as they cite it (Remark (i), p. 565, and p. 571), and they conjecture it for $0 < r < \frac12$
(p. 571) and for any linkage between the modifier and the selected loci (p. 569).

For the two-allele mutation modifier of Liberman and Feldman (1986b), as Altenberg and Feldman cite it, linear
variation entails $\nu_{ij} = b\mu_{ij}$ for all $i, j$, the assumption under which those authors obtain reduction;
the recombination modifier of Model I of Feldman, Christiansen and Brooks (1980) with $r = 0$ produces linear
variation, and Result 3 applies to it (pp. 565–566). It allows several alleles at each selected locus, several selected loci (with complete
interference between crossovers and a modifier that controls every crossover event among them), fitnesses that
depend on the linkage phase in multiple heterozygotes, and different recombination fractions in different double
heterozygotes for a given modifier genotype (p. 569). A modifier of recombination between loci that also mutate
does not produce linear variation, and there, under some conditions, a modifier allele that increases
recombination can invade (pp. 569–570).

## Proof sketch

Altenberg and Feldman's proof (Appendix, p. 571). At $r = 0$ the recursion for the frequencies of the haplotypes
carrying $M_2$, their (34), is $\epsilon' = [(1 - m_{21})I + m_{21}\hat Y_1]\hat D\epsilon = \Omega_2\hat D\epsilon$.
Since $\hat v$ is a strictly positive eigenvector of $\hat Y_1\hat D$ with eigenvalue $1$, the Perron–Frobenius
theorem gives $\rho(\hat Y_1\hat D) = 1$, the value at $m_{21} = 1$. They then use Theorem 5.2 of Karlin (1982),
which they quote: if $M$ is an irreducible stochastic matrix and $M_\alpha = (1 - \alpha)I + \alpha M$, then for any
positive diagonal matrix $D \ne cI$, $\rho(M_\alpha D)$ is strictly decreasing as $\alpha$ increases. So
$\rho(\Omega_2\hat D)$ is nonincreasing in $m_{21}$ and equals $1$ at $m_{21} = 1$, which gives
$\rho(\Omega_2\hat D) \ge 1$ for $m_{21} < 1$ and $\rho(\Omega_2\hat D) \le 1$ for $m_{21} > 1$. Derived here: the strict
inequalities for an irreducible $\Omega_2$ follow from the strict decrease, as the Expansion details.

## Expansion

The following are derived here, not stated in the sources.

- Karlin's theorem holds for column stochastic matrices such as $\hat Y_1$ as well as for row stochastic ones:
  $[(1 - \alpha)I + \alpha M^{\top}]D$ is the transpose of $D[(1 - \alpha)I + \alpha M]$, which is similar to
  $[(1 - \alpha)I + \alpha M]D$ through $D$, so the two have the same spectral radius.
- For $m_{21} > 0$, $\Omega_2$ has the off-diagonal zero pattern of $\hat Y_1$, so it is irreducible exactly when
  $\hat Y_1$ is; for $m_{21} = 0$, $\Omega_2 = I$, which is reducible when $n \ge 2$.
- The value $m_{21} > 1$ is allowed when the linear variation above stays nonnegative. Then $\Omega_2$ is itself a
  stochastic matrix, irreducible when $\hat Y_1$ is, and for $0 \le \alpha \le m_{21}$,
  $(1 - \alpha)I + \alpha\hat Y_1 = (1 - \beta)I + \beta\Omega_2$ with $\beta = \alpha/m_{21} \in [0, 1]$, so Karlin's
  theorem applied to $\Omega_2$ gives the strict decrease on the whole range $[0, m_{21}]$.
- $\hat D \ne cI$ for every $c$: since $\sum_i \hat v_i\hat w_i/\hat{\bar w} = 1$ and every $\hat v_i > 0$, $\hat D = cI$ forces
  $c = 1$ and $\hat V = 0$. With the strict decrease in $m_{21}$ and $\rho(\hat Y_1\hat D) = 1$, this gives item 1.
- For the two-locus recombination modifier of Feldman, Christiansen and Brooks, with the selected haplotypes
  $A_1B_1$, $A_1B_2$, $A_2B_1$, $A_2B_2$ of Altenberg and Feldman's Table 2 and recombination fractions $r_1 > 0$ in
  $M_1/M_1$ and $r_2$ in $M_2/M_1$ between the two selected loci, a modifier absolutely linked to the $A$ locus
  transmits the haplotype $A_j$ unchanged with probability $1 - r_1$ and otherwise the haplotype with the $A$ allele
  of $A_j$ and the $B$ allele of $A_k$. So $T(2i \leftarrow 2j \mid 1k)$ is linear variation with
  $m_{21} = r_2/r_1$, and so is $\tilde T$ when $\tilde T = T$; both stay nonnegative for every recombination
  fraction $0 \le r_2 \le \frac12$. The entry $(\hat Y_1)_{ij}$ vanishes unless $A_i$ and
  $A_j$ carry the same $A$ allele, so $\hat Y_1$ and $\Omega_2$ are reducible, block diagonal in the $A$ allele as
  Altenberg and Feldman's display on p. 566 shows, and item 2 is what Result 3 gives in that case:
  $\rho(\Omega_2\hat D) \ge 1$ when $r_2 < r_1$ and $\rho(\Omega_2\hat D) \le 1$ when $r_2 > r_1$.

## Depends on

- [External local stability matrix of a neutral transmission modifier](external-stability-matrix-of-a-transmission-modifier.md)
- [Irreducible matrix](../../../../Analysis/numerical-analysis/stationary-iterative-methods/irreducible-matrix.md)

## Proof depends on

- [Perron–Frobenius theorem for irreducible nonnegative matrices](../../../../LinearAlgebra/special-matrices/perron-frobenius-theorem/perron-frobenius.md)

## Sources

- L. Altenberg and M. W. Feldman, "Selection, generalized transmission and the evolution of modifier genes. I.
  The reduction principle", *Genetics* 117 (1987), 559–572, <https://doi.org/10.1093/genetics/117.3.559>, read
  in the scan of the published article at PubMed Central (PMC1203230): p. 561, Table 2 (recombination);
  p. 564, Case 2 and Definition 2 (linear variation); p. 565, (20)–(26) and Result 3 with Remarks (i) and (ii);
  pp. 565–566, the mutation and recombination modifiers that produce linear variation; pp. 569–570, the discussion
  of Result 3 and of nonlinear variation; Appendix, p. 571, the proof of Result 3, (34), with the statement of
  Theorem 5.2 of S. Karlin, *Evol. Biol.* 14 (1982), 61–204, as quoted there.
- M. W. Feldman, F. B. Christiansen and L. D. Brooks, "Evolution of recombination in a constant environment",
  *Proc. Natl. Acad. Sci. USA* 77 (1980), 4838–4841, <https://doi.org/10.1073/pnas.77.8.4838>, p. 4839, Model I
  (three diallelic loci $M/m$, $A/a$, $B/b$, recombination fractions $r_1$, $r_2$, $r_3$ between $A/a$ and $B/b$
  produced by $MM$, $Mm$ and $mm$, and $R$ between $M/m$ and $A/a$).

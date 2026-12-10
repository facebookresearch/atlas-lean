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
$r = 0$. Here $m_{21}$ is the "hit" rate for the modifier genotype $M_2/M_1$ relative to that for $M_1/M_1$, which
their definition scales to $m_{11} = 1$ (p. 565); unscaled, the conditions read $m_{21}/m_{11} < 1$ and
$m_{21}/m_{11} > 1$ (p. 571). They state the result as: "A new allele at a modifier locus that is absolutely
linked to a set of selected loci is introduced into a population near an equilibrium in which the modifier is
fixed, with a nonzero selection potential for the selected haplotypes. If the new modifier allele produces linear
variation in the transmission of the selected loci, then if $\Omega_2$ is irreducible (reducible) a) the new
modifier allele will increase (not decrease) in frequency at a geometric rate if it brings the transmission closer
to perfect transmission, i.e., $m_{21}/m_{11} < 1$ and b) it will decrease (not increase) in frequency at a
geometric rate if it takes the transmission further away from perfect transmission, i.e., $m_{21}/m_{11} > 1$."
(p. 565). Just before it they note that "$M_2$ will increase when rare if and only if" $\rho(\Omega_2\hat D) > 1$
(p. 565), with the external stability properties of their (19) (p. 563). Their Remark (i) reads: "The result is
proven for $r = 0$ but will hold also for sufficiently small positive values of $r$ (Karlin and McGregor 1972)
when $\mathbf Y_2$ is irreducible." (p. 565). The Appendix says: "From the theory of small parameters (Karlin and
McGregor 1972), when $\hat Y_1$ is irreducible, Result 3 holds also for some range of $r > 0$. The general case
$0 < r < \frac12$ is conjectured to hold also." (p. 571). They also write: "We conjecture that our results for
linear variation will hold for arbitrary levels of linkage between the modifier and selected genes." (p. 569).

For the two-allele mutation modifier of Liberman and Feldman (1986b), as Altenberg and Feldman cite it, linear
variation entails $\nu_{ij} = b\mu_{ij}$ for all $i, j$, the assumption under which those authors obtain reduction;
the recombination modifier of Model I of Feldman, Christiansen and Brooks (1980) with $r = 0$ produces linear
variation, and Result 3 applies to it (pp. 565–566). It allows several alleles at each selected locus, several
selected loci (with complete interference between crossovers and a modifier that controls every crossover event
among them), fitnesses that depend on the linkage phase in multiple heterozygotes, and different recombination
fractions in different double heterozygotes for a given modifier genotype (p. 569). A modifier of recombination between loci that also mutate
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
$\rho(\Omega_2\hat D) \ge 1$ for $m_{21} < 1$ and $\rho(\Omega_2\hat D) \le 1$ for $m_{21} > 1$, the conclusion they print
(p. 571).

## Depends on

- [External local stability matrix of a neutral transmission modifier](external-stability-matrix-of-a-transmission-modifier.md)
- [Irreducible matrix](../../../../Analysis/numerical-analysis/stationary-iterative-methods/irreducible-matrix.md)

## Proof depends on

- [Perron–Frobenius theorem for irreducible nonnegative matrices](../../../../LinearAlgebra/special-matrices/perron-frobenius-theorem/perron-frobenius.md)

## Sources

- L. Altenberg and M. W. Feldman, "Selection, generalized transmission and the evolution of modifier genes. I.
  The reduction principle", *Genetics* 117 (1987), 559–572, <https://doi.org/10.1093/genetics/117.3.559>, read
  in the scan of the published article at PubMed Central (PMC1203230): p. 561, Table 2 (recombination);
  p. 563, (19) (external stability); p. 564, Case 2 and Definition 2 (linear variation); p. 565, (20)–(26) and Result 3 with Remarks (i) and (ii);
  pp. 565–566, the mutation and recombination modifiers that produce linear variation; pp. 569–570, the discussion
  of Result 3 and of nonlinear variation; Appendix, p. 571, the proof of Result 3, (34), with the statement of
  Theorem 5.2 of S. Karlin, *Evol. Biol.* 14 (1982), 61–204, as quoted there.
- M. W. Feldman, F. B. Christiansen and L. D. Brooks, "Evolution of recombination in a constant environment",
  *Proc. Natl. Acad. Sci. USA* 77 (1980), 4838–4841, <https://doi.org/10.1073/pnas.77.8.4838>, p. 4839, Model I
  (three diallelic loci $M/m$, $A/a$, $B/b$, recombination fractions $r_1$, $r_2$, $r_3$ between $A/a$ and $B/b$
  produced by $MM$, $Mm$ and $mm$, and $R$ between $M/m$ and $A/a$).

# Invasion by a modifier allele that eliminates imperfect transmission

At an equilibrium $\hat z$ of the
[neutral transmission modifier model](external-stability-matrix-of-a-transmission-modifier.md), with marginal
fitnesses $\hat w_i > 0$, mean fitness $\hat{\bar w}$, $\hat D = \operatorname{diag}(\hat w_i/\hat{\bar w})$ and
selection potential $\hat V$, let $\hat v_i = \sum_b \hat z_{bi}$ be the frequency of the selected haplotype $A_i$,
and suppose that every selected haplotype is present, $\hat v_i > 0$ for all $i$ (a hypothesis added here). Let a
new modifier allele $M_a$ eliminate imperfect transmission at the selected loci,
$T(ai \leftarrow aj \mid bk) = \tilde T(ai \leftarrow aj \mid bk) = \delta_{ij}$ for all $i, j, b, k$. Then its matrix
$\Omega_a$ is $(1 - r)I + rQ$, where $Q$ has entries $Q_{ij} = \hat v_iw_{ij}/\hat w_j$, and, with
$\operatorname{var}(\hat w_i/\hat{\bar w}) = \hat{\bar w}^{-2}\sum_i \hat v_i(\hat w_i^2 - \hat{\bar w}^2)$ the variance of
the relative marginal fitnesses of the selected haplotypes:

1. if $\hat V > 0$, then $\rho(\Omega_a\hat D) > 1$ for every $r$ with $0 \le r \le \frac12$;
2. if $r = 0$, then $\rho(\Omega_a\hat D) = 1 + \hat V = \max_i(\hat w_i/\hat{\bar w})$;
3. $\rho(\Omega_a\hat D) \ge 1 + \operatorname{var}(\hat w_i/\hat{\bar w})$ for every $r$ with $0 \le r \le \frac12$;
4. for given viabilities and haplotype frequencies, $\rho(\Omega_a\hat D)$ is a nonincreasing function of $r$ on
   $[0, \frac12]$;
5. $\hat V \ge \operatorname{var}(\hat w_i/\hat{\bar w})$.

## Remarks

This is Result 2 of Altenberg and Feldman (p. 564), for which their Appendix computes $\Omega_a$, their (32),
and the bound of item 3, their (33). By the external stability criterion, their (19), item 1 says that a
population at equilibrium with a nonzero selection potential can always be invaded by a new modifier allele that
eliminates imperfect transmission at the selected loci, for any amount of linkage of the modifier to them, and
item 2 that for a modifier locus absolutely linked to the selected loci the spectral radius equals one plus the
selection potential. They state item 4 as: the selective advantage of such a modifier allele decreases with looser
linkage to the selected haplotypes, and item 5 as: the selection potential is always greater than the population
variance in the marginal fitnesses, which they note holds also for populations that are not at equilibrium
(Remark (i), p. 564). Result 2 holds whatever the linkage arrangements of the modifier alleles segregating at the
equilibrium, which may control their own linkage to the selected loci; the new allele must lie outside the
selected haplotype, with a single recombination fraction $r$ to the nearest selected locus (Remark (ii),
p. 564).

The hypothesis that every selected haplotype is present is added here. Altenberg and Feldman assume
polymorphism in the selected haplotypes and that a new modifier allele does not transform the haplotypes present
at equilibrium into haplotypes that are absent (p. 564), and in Case 2 they take every selected haplotype present,
$\hat z_{1k} = \hat v_k > 0$ for all $k$ (p. 565). Why item 1 needs it is in the Expansion.

## Proof sketch

Altenberg and Feldman's proof (Appendix, p. 571). With perfect transmission in every genotype carrying $M_a$,
the linearized recursion is $\epsilon' = [(1 - r)I + rQ]\hat D\epsilon$, and $Q = D_1WD_2$ with
$D_1 = \operatorname{diag}(\hat v)$ and $D_2 = \operatorname{diag}(\hat w_i^{-1})$. The eigenvalues of $Q$ are real,
since $Q$ has the eigenvalues of the symmetric matrix $(D_2D_1)^{1/2}W(D_1D_2)^{1/2}$, and lie in $[-1, 1]$ since
$Q$ is stochastic; so for $0 \le r \le \frac12$ those of $(1 - r)I + rQ$ lie in $[0, 1]$, and the symmetric
matrix $(D_1D_2)^{1/2}[(1 - r)(D_1D_2)^{-1} + rW](D_1D_2)^{1/2}$, which has the same eigenvalues, is positive
semidefinite. They then apply Theorem 5.1, Corollary F.2, of Karlin (1982), which they quote: for a positive
diagonal matrix $D$ and a matrix $M$ symmetrizable to a positive semidefinite matrix, with $M\xi = \xi$,
$e^{\top}M = e^{\top}$ and $e^{\top}\xi = 1$, $\rho(MD) \ge \sum_i \xi_iD_i$. Here $\xi = \hat D\hat v$, since
$Q\hat D\hat v = \hat D\hat v$, which gives
$\rho(\Omega_a\hat D) \ge \sum_i \hat v_i(\hat w_i/\hat{\bar w})^2 = 1 + \operatorname{var}(\hat w_i/\hat{\bar w})$,
item 3, and $\rho(\Omega_a\hat D) > 1$ when the $\hat w_i$ are not all equal, item 1. For $r = 0$, $\Omega_a = I$ and
$\rho(\hat D) = \max_i(\hat w_i/\hat{\bar w})$, item 2. Item 4 follows from Theorem 5.2 of Karlin (1982), as they
quote it: $\rho([(1 - \alpha)I + \alpha M]D)$ is a decreasing function of $\alpha$ for a stochastic matrix $M$ and a
positive diagonal matrix $D$. They present item 5 as an incidental implication of items 2 and 4 and Definition 1.
Derived here: item 5 is items 2 and 3 at $r = 0$, since there $\rho(\Omega_a\hat D) = 1 + \hat V$.

## Expansion

The following are derived here, not stated in the sources.

- Since $\hat{\bar w} = \sum_{j, k}w_{jk}\hat v_j\hat v_k = \sum_i \hat v_i\hat w_i$, the relative marginal fitnesses
  $\hat w_i/\hat{\bar w}$ average to $1$ under $\hat v$. With every $\hat v_i > 0$, $\hat V > 0$ therefore holds exactly when
  the $\hat w_i$ are not all equal, which is the condition the proof of item 1 uses, and
  $\operatorname{var}(\hat w_i/\hat{\bar w}) = \sum_i \hat v_i(\hat w_i/\hat{\bar w} - 1)^2$.
- In item 5 equality holds exactly when the $\hat w_i$ are all equal, both sides then being $0$: with
  $x_i = \hat w_i/\hat{\bar w} > 0$ and $\sum_i \hat v_ix_i = 1$,
  $\max_i x_i - \sum_i \hat v_ix_i^2 = \sum_i \hat v_ix_i(\max_k x_k - x_i)$, a sum of nonnegative terms that vanishes
  only when every $x_i$ equals $\max_k x_k$. So the inequality is strict when $\hat V > 0$.
- The hypothesis $\hat v_i > 0$ for all $i$ is needed for item 1, whose selection potential is a maximum over all
  haplotypes while the variance only weighs those present, even at a polymorphic equilibrium. Altenberg and
  Feldman's proof presumes it, as it uses $(D_1D_2)^{-1}$ with $D_1 = \operatorname{diag}(\hat v)$. Take $n = 3$,
  $w_{11} = w_{22} = w_{33} = 1$, $w_{12} = 2$, $w_{13} = w_{23} = 3$, a resident allele $M_b$ with perfect transmission
  and $\hat v = (\frac12, \frac12, 0)$, an equilibrium, stable to perturbations of the frequencies of $A_1$ and $A_2$
  by their overdominance. Then $\hat w = (\frac32, \frac32, 3)$, $\hat{\bar w} = \frac32$ and $\hat V = 1$, and for
  $r = \frac12$,
  $\Omega_a\hat D = \begin{pmatrix} \frac23 & \frac13 & \frac12 \\ \frac13 & \frac23 & \frac12 \\ 0 & 0 & 1 \end{pmatrix}$,
  whose eigenvalues are $1$, $\frac13$ and $1$, so its spectral radius is $1$. Both of Altenberg and Feldman's generic
  assumptions hold here: the selected haplotypes are polymorphic, and $M_a$ transforms no haplotype.

## Depends on

- [External local stability matrix of a neutral transmission modifier](external-stability-matrix-of-a-transmission-modifier.md)

## Sources

- L. Altenberg and M. W. Feldman, "Selection, generalized transmission and the evolution of modifier genes. I.
  The reduction principle", *Genetics* 117 (1987), 559–572, <https://doi.org/10.1093/genetics/117.3.559>, read
  in the scan of the published article at PubMed Central (PMC1203230): p. 563, (14) (perfect transmission in
  the genotypes carrying a modifier allele); p. 564, the generic assumptions, Case 1 and Result 2 (a)–(e) with
  Remarks (i) and (ii); Appendix, p. 571, the proof of Result 2, (32) and (33), with the statements of Theorem
  5.1, Corollary F.2, and Theorem 5.2 of S. Karlin, *Evol. Biol.* 14 (1982), 61–204, as quoted there.

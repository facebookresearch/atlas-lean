# Invasion by a modifier allele that eliminates imperfect transmission

At an equilibrium $\hat z$ of the
[neutral transmission modifier model](external-stability-matrix-of-a-transmission-modifier.md), with marginal
fitnesses $\hat w_i > 0$, mean fitness $\hat{\bar w}$, $\hat D = \operatorname{diag}(\hat w_i/\hat{\bar w})$ and
selection potential $\hat V$, let $\hat v_i = \sum_b \hat z_{bi}$ be the frequency of the selected haplotype $A_i$.
The page assumes that every selected haplotype is present, $\hat v_i > 0$ for all $i$. Let a new modifier allele
$M_a$ eliminate imperfect transmission at the selected loci,
$T(ai \leftarrow aj \mid bk) = \tilde T(ai \leftarrow aj \mid bk) = \delta_{ij}$ for all $i, j, b, k$. Then its matrix
$\Omega_a$ is $(1 - r)I + rQ$, where $Q$ has entries $Q_{ij} = \hat v_iw_{ij}/\hat w_j$, and, with
$\operatorname{var}(\hat w_i/\hat{\bar w}) = \hat{\bar w}^{-2}\sum_i \hat v_i(\hat w_i^2 - \hat{\bar w}^2)$ the variance of
the relative marginal fitnesses of the selected haplotypes:

1. if $\hat V \ne 0$, then $\rho(\Omega_a\hat D) > 1$ for every $r$ with $0 \le r \le \frac12$;
2. if $r = 0$, then $\rho(\Omega_a\hat D) = 1 + \hat V = \max_i(\hat w_i/\hat{\bar w})$;
3. $\rho(\Omega_a\hat D) \ge 1 + \operatorname{var}(\hat w_i/\hat{\bar w})$ for every $r$ with $0 \le r \le \frac12$;
4. for given viabilities and haplotype frequencies, $\rho(\Omega_a\hat D)$ is a nonincreasing function of $r$ on
   $[0, \frac12]$;
5. $\hat V \ge \operatorname{var}(\hat w_i/\hat{\bar w})$.

## Remarks

This is Result 2 of Altenberg and Feldman (p. 564), for which their Appendix computes $\Omega_a$, their (32),
and the bound of item 3, their (33). Its part (a) reads: "A population at equilibrium with a nonzero selection
potential can always be invaded by a new modifier allele that eliminates imperfect transmission at the selected
loci, for any amount of linkage of the modifier to these loci." (p. 564). Their proof of it begins "We must show
that the spectral radius $\rho(\Omega_a\hat D) = \rho\{[(1 - r)I + rQ]\hat D\} > 1$, for all $0 \le r \le \frac12$"
(p. 571), which is item 1. Items 2 and 3 are their parts (b) and (c). Parts (d) and (e), items 4 and 5, read: "For
a given set of equilibrium fitnesses and haplotype frequencies, the selective advantage of a new modifier allele
that eliminates imperfect transmission decreases with looser linkage to the selected haplotypes" and "The
selection potential is always greater than the population variance in the marginal fitnesses", which, they note,
holds also for populations that are not at equilibrium (Remark (i), p. 564). The page states items 4 and 5 in weak
forms, "nonincreasing" and $\ge$, where parts (d) and (e) say "decreases" and "greater than". Result 2 holds whatever the linkage
arrangements of the modifier alleles segregating at the equilibrium, which may control their own linkage to the
selected loci; the new allele must lie outside the selected haplotype, with a single recombination fraction $r$ to
the nearest selected locus (Remark (ii), p. 564).

The page adds to Result 2 the assumption $\hat v_i > 0$ for all $i$. Altenberg and Feldman's generic assumptions
are "(1) There is polymorphism in the selected haplotypes, and (2) new modifier alleles do not cause the selected
haplotypes present at equilibrium to be transformed into haplotypes not present" (p. 564), and in Case 2 they
write "In this case $\hat z_{1k} = \hat v_k > 0$ for all $k$" (p. 565).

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
positive diagonal matrix $D$. Item 5 is, in their words, "an incidental implication of Results 2b and 2d and
Definition 1" (p. 571).

## Depends on

- [External local stability matrix of a neutral transmission modifier](external-stability-matrix-of-a-transmission-modifier.md)

## Sources

- L. Altenberg and M. W. Feldman, "Selection, generalized transmission and the evolution of modifier genes. I.
  The reduction principle", *Genetics* 117 (1987), 559–572, <https://doi.org/10.1093/genetics/117.3.559>, read
  in the scan of the published article at PubMed Central (PMC1203230): p. 563, (14) (perfect transmission in
  the genotypes carrying a modifier allele); p. 564, the generic assumptions, Case 1 and Result 2 (a)–(e) with
  Remarks (i) and (ii); p. 565, Case 2 ($\hat z_{1k} = \hat v_k > 0$); Appendix, p. 571, the proof of Result 2, (32) and (33), with the statements of Theorem
  5.1, Corollary F.2, and Theorem 5.2 of S. Karlin, *Evol. Biol.* 14 (1982), 61–204, as quoted there.

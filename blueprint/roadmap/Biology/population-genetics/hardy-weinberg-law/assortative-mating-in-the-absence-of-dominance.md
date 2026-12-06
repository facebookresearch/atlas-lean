# Genotype proportions under complete assortative mating without dominance and with equal fertility

At a locus with two alleles $A$ and $a$, let generation $G_1$ of a population consist of $r$ individuals of
genotype $AA$, $s$ of genotype $Aa$ and $t$ of genotype $aa$, where $r, s, t \ge 0$. Mating is assortative by
genotype: $AA$ mates only with $AA$, $Aa$ only with $Aa$ and $aa$ only with $aa$, and by
[Mendel's law of segregation](transmit.md) $AA \times AA$ gives only $AA$ progeny, $Aa \times Aa$ gives $AA$, $Aa$
and $aa$ progeny in the proportions $1 : 2 : 1$, and $aa \times aa$ gives only $aa$ progeny. The progeny of each of
the three genotype groups are in proportion to its number of members, as when every mother has the same number of
progeny. Then the numbers of $AA$, $Aa$ and $aa$ individuals in generation $G_2$ are proportional to

$$\frac{4r + s}{4}, \qquad \frac{2s}{4}, \qquad \frac{s + 4t}{4},$$

and, for every $n \ge 2$, the numbers of $AA$, $Aa$ and $aa$ individuals in generation $G_n$ are proportional to

$$\frac{2^n r + (2^{n-1} - 1)s}{2^n}, \qquad \frac{2s}{2^n}, \qquad \frac{(2^{n-1} - 1)s + 2^n t}{2^n}.$$

## Depends on

- [Mendel's law of segregation](transmit.md)

## Proof sketch

Derived here; Wentworth and Remick give the computation of $G_2$ and the terms $G_3$ and $G_4$ (p. 612). The $AA$
group leaves progeny in proportion to $r$, all $AA$; the $Aa$ group leaves progeny in proportion to $s$, a quarter
$AA$, a half $Aa$ and a quarter $aa$; and the $aa$ group leaves progeny in proportion to $t$, all $aa$. Adding gives
$r + s/4$, $s/2$ and $t + s/4$, which are the numbers given for $G_2$. Applied to $G_n$ with the numbers of the
statement, the same step halves the heterozygote term $2s/2^n$ and adds a quarter of it to each homozygote term, and

$$\frac{2^n r + (2^{n-1} - 1)s}{2^n} + \frac{s}{2^{n+1}} = \frac{2^{n+1} r + (2^n - 1)s}{2^{n+1}},$$

and symmetrically for $aa$, which is the statement for $n + 1$; induction on $n$ from $n = 2$ completes the proof.

## Remarks

This is Wentworth and Remick's assortative mating in the absence of dominance, with their numbering of
generations: $G_1$ is the generation in which the mating is first practiced (p. 615). They give every mother the
same number $m$ of progeny, so that the $r$ $AA$ mothers of $G_1$ have $mr$ $AA$ offspring, the $s$ $Aa$ mothers
have $\frac{ms}{4}\,AA + \frac{2ms}{4}\,Aa + \frac{ms}{4}\,aa$ offspring and the $t$ $aa$ mothers have $mt$ $aa$
offspring, so that $G_2$ is $\frac m4(4r + s)\,AA + \frac{2m}{4}s\,Aa + \frac m4(s + 4t)\,aa$; since $m$ does not
affect the ratio, they drop it and obtain the series $G_2$, $G_3$, $G_4$ and its general term, their (4) (p. 612).
They state that the expression satisfies any values of $r$, $s$ and $t$ from $0$ up, that as the generations pass
the homozygous groups increase at the expense of the heterozygous, and that the formula is similar to the one
Jennings (1916) obtained, in his section (28), for self-fertilization (p. 612). In discussing assortative mating
with dominance, they name as the principal pitfall keeping the numbers of progeny of each of the different groups in
proportion to the number of parents (p. 611).

For one factor without dominance and with the two alleles equally numerous, Wright gives the series $\frac12$,
$\frac14$, $\frac18$, $\frac1{16}$, … of percentages of heterozygosis in successive generations of assortative
mating (p. 144). His general formulae, which assume no dominance (p. 146), give for perfect assortative mating with
one factor $p = \frac12 p'$, where $p$ and $p'$ are the percentages of heterozygosis in a generation and the one
before it: the percentage of heterozygosis halves with every generation (p. 152). He adds that with perfect
assortative mating, no dominance and no variation which is not genetic, there is no equilibrium until heterozygosis
is entirely eliminated (p. 153).

Felsenstein defines assortative mating as preferential mating of individuals with similar phenotypes, with the
example of a locus at which $aa$ individuals mate only with $aa$ individuals and $A-$ individuals ($AA$ or $Aa$) only
with $A-$ individuals, and distinguishes it from inbreeding, to which his Chapter V is restricted (Section V.1,
p. 217). Wentworth and Remick treat assortative mating with dominance separately, with another general formula
(pp. 612–614), and Wright gives another series of percentages of heterozygosis for it (p. 144).

## Expansion

The following are derived here, not stated in the sources.

- The three numbers given for $G_n$ sum to $r + s + t$, as do those given for $G_2$. So when $r + s + t > 0$, the
  proportions $P_n$, $H_n$ and $Q_n$ of $AA$, $Aa$ and $aa$ individuals in $G_n$ are those numbers divided by
  $r + s + t$, and the statement applied with $G_n$ in place of $G_1$ gives
  $H_{n+1} = H_n/2$, $P_{n+1} = P_n + H_n/4$ and $Q_{n+1} = Q_n + H_n/4$ for every $n \ge 1$.
- The allele frequency $p = P_n + H_n/2$ is the same in every generation, $H_n = 2^{-(n-1)}H_1$,
  $P_n = p - H_n/2$ and $Q_n = 1 - p - H_n/2$. So as $n \to \infty$ the proportions tend to $p$, $0$ and $1 - p$.
- These are the genotype recursions of a population that reproduces only by self-fertilization, in which
  homozygotes breed true and a heterozygote gives $AA$ one-quarter of the time, $aa$ one-quarter of the time and $Aa$
  half of the time (Felsenstein, Section V.9, pp. 232–233, for self-fertilizing lines). The agreement concerns the
  genotype proportions only, not the pedigrees or their relations of identity by descent.
- Requiring only that mates have the same genotype does not fix the weights of the three crosses. If two parents are
  drawn independently from proportions $P$, $H$, $Q$ and only pairs of equal genotype are kept, each with the same
  number of progeny, the crosses $AA \times AA$, $Aa \times Aa$ and $aa \times aa$ have weights proportional to $P^2$,
  $H^2$ and $Q^2$, and the progeny proportions are $(P^2 + H^2/4)/S$, $(H^2/2)/S$ and $(Q^2 + H^2/4)/S$ with
  $S = P^2 + H^2 + Q^2$. For $P = Q = \frac14$ and $H = \frac12$ this gives $\frac13$ heterozygotes, against
  $\frac14$ under the rule of the statement.

## Sources

- E. N. Wentworth and B. L. Remick, "Some breeding properties of the generalized Mendelian population", *Genetics* 1 (1916), 608–616, <https://doi.org/10.1093/genetics/1.6.608>: p. 608, the population $r\,AA + s\,Aa + t\,aa$, their (1); p. 611, keeping the progeny of each group in proportion to the number of parents; "Assortative mating in the absence of dominance", pp. 611–612, the three matings, $m$ progeny from each mother, $G_2$ to $G_4$ and the general term (4), the values of $r$, $s$ and $t$ allowed, and the comparison with self-fertilization; "Assortative mating in the presence of dominance", pp. 612–614; p. 615, the numbering of generations.
- S. Wright, "Systems of mating. III. Assortative mating based on somatic resemblance", *Genetics* 6 (1921), 144–161, <https://doi.org/10.1093/genetics/6.2.144>: "Variation due to one unit factor", p. 144; "General formulae", p. 146; "Checks on theory", p. 152; "Equilibrium", p. 153.
- J. Felsenstein, *Theoretical Evolutionary Genetics* (GENOME 562 course text, University of Washington, version of December 2019), <https://felsenst.github.io/pgbook/pgbook.pdf>, Section V.1 "Introduction", p. 217 (assortative mating and inbreeding); Section V.9 "Regular Systems of Inbreeding: Selfing", pp. 231–233 (self-fertilizing lines).

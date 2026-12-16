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

## Expansion

Statement prerequisites:

- [Mendel's law of segregation](transmit.md)

## Remarks

This is Wentworth and Remick's assortative mating in the absence of dominance, whose matings they list as $AA$ by
$AA$ with $AA$ progeny, $Aa$ by $Aa$ with $AA+2Aa+aa$ progeny and $aa$ by $aa$ with $aa$ progeny (p. 611). For the
numbers of progeny they take each female to reproduce at a constant rate $m$, so that the breeding ratios of each
type can be worked out from $m$ progeny per mother (p. 612). Then $r\,AA$ females in $G_1$ give $mr\,AA$ offspring in
$G_2$, $s\,Aa$ females give $\frac{ms}{4}AA + \frac{2ms}{4}Aa + \frac{ms}{4}aa$ and $t\,aa$ females give $mt\,aa$, so
that in total $G_2$ is $(G_2)\ \frac m4(4r+s)AA + \frac{2m}{4}s\,Aa + \frac m4(s+4t)aa$; as the constant $m$ does not
change the ratio, they drop it and print $G_2$, $G_3$, $G_4$ and the general term (4) of the series $G_2$ to $G_n$
(p. 612). They say that (4) holds for all values of $r$, $s$ and $t$ from 0 upwards (p. 612). In their numbering of
generations, $n = 1$ marks the first generation of such mating (p. 615). Discussing assortative mating with
dominance, they name as the main pitfall in finding this general expression keeping each group's number of progeny
proportional to its number of parents (p. 611). They also note that, plainly, the homozygous groups grow from
generation to generation at the heterozygous group's expense, and that their formula resembles the one Jennings
obtains in his section (28) for self-fertilization (p. 612).

Wright states that when the dominant and recessive allelomorphs are equally numerous in the population, the
percentages of heterozygosis in successive generations form the series $\frac12$, $\frac14$, $\frac18$,
$\frac1{16}$, etc., without dominance (p. 144). For his general formulae he assumes, for the time being, no dominance
(p. 146). For perfect assortative mating with one factor they give $p = \frac12 p'$, and he concludes that the
percentage of heterozygosis is thus halved in each generation, as the direct analysis found (p. 152). Here $p$ is the
percentage of heterozygosis among the progeny for one pair of factors (p. 148), and primes mark the generation before
(p. 147). He adds that with perfect assortative mating, without dominance and with all variation genetic ($m = 1$),
equilibrium comes only once heterozygosis has been eliminated entirely (p. 153).

Felsenstein distinguishes two main kinds of non-random mating, assortative mating, in which individuals of similar
phenotype preferentially mate with each other, and inbreeding, and his chapter deals only with inbreeding (Section
V.1, p. 217). Wentworth and Remick treat assortative mating with dominance separately,
with another general formula (pp. 612–614), and Wright gives another series of percentages of heterozygosis for it
(p. 144).

## Sources

- E. N. Wentworth and B. L. Remick, "Some breeding properties of the generalized Mendelian population", *Genetics* 1 (1916), 608–616, <https://doi.org/10.1093/genetics/1.6.608>: p. 608, the population $r\,AA + s\,Aa + t\,aa$, their (1); p. 611, keeping the progeny of each group in proportion to the number of parents; "Assortative mating in the absence of dominance", pp. 611–612, the three matings, $m$ progeny from each mother, $G_2$ to $G_4$ and the general term (4), the values of $r$, $s$ and $t$ allowed, and the comparison with self-fertilization; "Assortative mating in the presence of dominance", pp. 612–614; p. 615, the numbering of generations.
- S. Wright, "Systems of mating. III. Assortative mating based on somatic resemblance", *Genetics* 6 (1921), 144–161, <https://doi.org/10.1093/genetics/6.2.144>: "Variation due to one unit factor", p. 144; "General formulae", pp. 146–148; "Checks on theory", p. 152; "Equilibrium", p. 153.
- J. Felsenstein, *Theoretical Evolutionary Genetics* (GENOME 562 course text, University of Washington, version of December 2019), <https://felsenst.github.io/pgbook/pgbook.pdf>, Section V.1 "Introduction", p. 217 (assortative mating and inbreeding).

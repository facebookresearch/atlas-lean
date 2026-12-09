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

This is Wentworth and Remick's assortative mating in the absence of dominance, whose matings they list as "$AA$ by
$AA$ giving $AA$ progeny", "$Aa$ by $Aa$ giving $AA+2Aa+aa$ progeny" and "$aa$ by $aa$ giving $aa$ progeny"
(p. 611). For the numbers of progeny they write: "the females may be assumed to have a constant rate of
reproduction, $m$, and the ratios for breeding each type may be determined on the basis of $m$ progeny from each
mother" (p. 612). They continue: "Thus $r\,AA$ females in $G_1$ would produce $mr\,AA$ offspring in $G_2$; $s\,Aa$
females in $G_1$ would oroduce [sic] $\frac{ms}{4}AA + \frac{2ms}{4}Aa + \frac{ms}{4}aa$ offspring in $G_2$; and
$t\,aa$ females would produce $mt\,aa$ offspring in $G_2$. When totalled $G_2$ would become
$(G_2)\ \frac m4(4r+s)AA + \frac{2m}{4}s\,Aa + \frac m4(s+4t)aa$. Since $m$ is a constant that does not affect the
ratio, it may be eliminated, and the series $G_2$ to $G_n$ becomes", after which they print $G_2$, $G_3$, $G_4$ and
the general term (4) (p. 612). Of (4) they write: "This expression satisfies any values of $r$, $s$, and $t$ from 0
up" (p. 612). Their numbering of generations makes "$n$ equals 1 in the generation in which the mating was first
practiced" (p. 615). In discussing assortative mating with dominance, they write: "The principal pitfall in
determining this general expression is involved in keeping the numbers of progeny of each of the different groups in
proportion to the number of parents" (p. 611). They also write: "It is obvious that, as the generations pass, the
homozygous groups will increase at the expense of the heterozygous", and "The formula here derived is similar to
that obtained by Jennings in his section (28), in the case of self fertilization" (p. 612).

Wright writes: "If there are an equal number of the dominant and recessive allelomorphs in the population, the
series of percentages of heterozygosis for successive generations runs $\frac12$, $\frac14$, $\frac18$,
$\frac1{16}$, etc., in the absence of dominance" (p. 144). For his general formulae he writes: "We will assume for
the present that there is no dominance" (p. 146). For perfect assortative mating with one factor they give
$p = \frac12 p'$, and he concludes: "Thus the percentage of heterozygosis halves with every generation as found by
direct analysis" (p. 152). Here $p$ is "the percentage of heterozygosis with respect to a single pair of factors
among the progeny" (p. 148), and primes mark the preceding generation: "using primes for the preceding generation"
(p. 147). He adds: "With perfect assortative mating, no dominance and no variation which is not genetic ($m = 1$),
there is no equilibrium until heterozygosis is entirely eliminated" (p. 153).

Felsenstein writes: "There are two important kinds of non-random mating: assortative mating and inbreeding. The
first is preferential mating of individuals with similar phenotypes", and "In this chapter we are concerned only
with inbreeding" (Section V.1, p. 217). Wentworth and Remick treat assortative mating with dominance separately,
with another general formula (pp. 612–614), and Wright gives another series of percentages of heterozygosis for it
(p. 144).

## Sources

- E. N. Wentworth and B. L. Remick, "Some breeding properties of the generalized Mendelian population", *Genetics* 1 (1916), 608–616, <https://doi.org/10.1093/genetics/1.6.608>: p. 608, the population $r\,AA + s\,Aa + t\,aa$, their (1); p. 611, keeping the progeny of each group in proportion to the number of parents; "Assortative mating in the absence of dominance", pp. 611–612, the three matings, $m$ progeny from each mother, $G_2$ to $G_4$ and the general term (4), the values of $r$, $s$ and $t$ allowed, and the comparison with self-fertilization; "Assortative mating in the presence of dominance", pp. 612–614; p. 615, the numbering of generations.
- S. Wright, "Systems of mating. III. Assortative mating based on somatic resemblance", *Genetics* 6 (1921), 144–161, <https://doi.org/10.1093/genetics/6.2.144>: "Variation due to one unit factor", p. 144; "General formulae", pp. 146–148; "Checks on theory", p. 152; "Equilibrium", p. 153.
- J. Felsenstein, *Theoretical Evolutionary Genetics* (GENOME 562 course text, University of Washington, version of December 2019), <https://felsenst.github.io/pgbook/pgbook.pdf>, Section V.1 "Introduction", p. 217 (assortative mating and inbreeding).

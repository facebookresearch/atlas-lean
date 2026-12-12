# Probability of nullisomy or monosomy in a multipolar division

Fix $p\ge 2$ labelled spindle poles and one daughter cell, represented by a pole $d$. Let $k\in\mathbb N$, with $k=0$ allowed. For each of the $k$ homologous chromosome copies, independently choose uniformly an unordered pair of distinct poles and send its two sister chromatids to those poles.

Let $X$ be the number of chosen pole pairs that contain $d$, equivalently the number of chromatids of this chromosome type received by the fixed daughter. Then

$$
P(X=0\text{ or }X=1)
=
\left(\frac{p-2}{p}\right)^k
+
\frac{2k\,(p-2)^{k-1}}{p^k}.
$$

Here $k-1$ is truncated subtraction on natural numbers. At $k=0$, the first term is $1$ and the second term is $0$, so the formula gives probability $1$ for the empty family of chromosome copies.

## Remarks

The daughter is nullisomic for the chromosome type when $X=0$ and monosomic when $X=1$. Take $M$ independent chromosome types with $k$ copies each, and let $q$ be the probability above. The number of types of which the fixed daughter receives at most one chromatid is then binomial with parameters $M$ and $q$, and the probability that at least one type is affected is

$$
1-(1-q)^M .
$$

The source gets the two summands of $q$ separately, for nullisomy (Equation 5) and monosomy (Equation 8), and the last formula from them (Equation 11); its Figure 3B–C evaluates it for $M=23$, $k=4$ and $p=3,4$.

For a bipolar division ($p = 2$) each daughter receives exactly one chromatid of every pair, so nullisomy is impossible for every $k \ge 1$ and monosomy for every $k \ge 2$ (for $k = 1$ it is certain). For a tetraploid cell ($k = 4$, $M = 23$) the per-chromosome nullisomy probability is $1/81$ for $p = 3$ and $1/16$ for $p = 4$, so a given daughter of a tripolar division lacks some chromosome with probability $1 - (80/81)^{23} \approx 0.25$, and a given daughter of a tetrapolar division with probability $1 - (15/16)^{23} \approx 0.77$ (these are per daughter, not per division), which explains the rapid loss of highly aneuploid progeny of multipolar divisions.

## Expansion

A single chromatid pair has $\binom{p}{2}$ equally likely placements, of which $\binom{p-1}{2}$ avoid a given pole; independence over the $k$ homologous pairs gives $\big(\binom{p-1}{2}/\binom{p}{2}\big)^k = ((p-2)/p)^k$. For monosomy, choose which of the $k$ pairs sends one chromatid to the given pole ($k$ ways), which other pole receives its sister ($p-1$ ways), and place the remaining $k-1$ pairs avoiding the pole: $k(p-1)\binom{p-1}{2}^{k-1}/\binom{p}{2}^k = 2k(p-2)^{k-1}/p^k$. Nullisomy and monosomy are disjoint events for one chromosome, and independence across the $M$ chromosomes gives the binomial counts and the complement formula.

## Sources

- N. C. Baudoin, J. M. Nicholson, K. Soto, O. Martin, J. Chen and D. Cimini, "Asymmetric clustering of centrosomes defines the early evolution of tetraploid cells", eLife 9 (2020) e54565, Materials and Methods ("Probabilistic model for karyotypic outcomes of multipolar divisions", Equations 1–11), <https://doi.org/10.7554/elife.54565>, PMCID PMC7250578.

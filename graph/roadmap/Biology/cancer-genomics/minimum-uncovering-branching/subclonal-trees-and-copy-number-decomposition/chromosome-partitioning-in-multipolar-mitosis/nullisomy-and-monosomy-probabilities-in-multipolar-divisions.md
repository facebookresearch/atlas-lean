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

The source's claims beyond the statement above.

- “Hence, the probability that any given pole and the corresponding daughter cell bears a nullisomy for Chr 1 reads as” $P(\text{nullisomy})=((p-2)/p)^k$. (Materials and Methods, Equation 5.)
- “Hence, the probability that any given pole and the corresponding daughter cell bears a monosomy for Chr 1 reads as” $P(\text{monosomy})=2k(p-2)^{k-1}/p^k$. (Materials and Methods, Equation 8.)
- “Because all chromosomes are independent of each other, the number of nullisomies in a cell follows a binomial distribution $B(M,q)$,” with $q=((p-2)/p)^k$; the source gives the analogous statement for monosomies with $q=2k(p-2)^{k-1}/p^k$. (Materials and Methods, after Equations 6 and 9.)
- “Plugging Equation 10 into Equation 1 yields the probability of nullisomy or monosomy in a cell,” namely

    $$
    1-\left(1-\frac{(p-2)^k+2k(p-2)^{k-1}}{p^k}\right)^M.
    $$

    (Materials and Methods, Equation 11.) The source presents the corresponding $M=23$, $k=4$, $p=3$ and $p=4$ results in Figure 3B–C.

## Sources

- N. C. Baudoin, J. M. Nicholson, K. Soto, O. Martin, J. Chen and D. Cimini, "Asymmetric clustering of centrosomes defines the early evolution of tetraploid cells", eLife 9 (2020) e54565, Materials and Methods ("Probabilistic model for karyotypic outcomes of multipolar divisions", Equations 1–11), <https://doi.org/10.7554/elife.54565>, PMCID PMC7250578.

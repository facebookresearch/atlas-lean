# Expected amino acids spent on abnormal proteins

For $K$ genes, where gene $i$ has $n_i$
codons and $y_i$ functional copies of its protein are needed, and a real number $u$,

$$\bar x(u) = \sum_{i} n_i \sum_{k \ge 0} k \, \mathrm{NB}\big(k; y_i, (1 - u)^{n_i}\big),$$

where $\mathrm{NB}(k; r, p) = \frac{r^{(k)}}{k!} p^r (1 - p)^k$, with the rising factorial
$r^{(k)}$, is the negative binomial mass of $k$ with shape $r$ and success probability $p$, and an
inner series that does not converge is read as $0$. For $0 < u < 1$, $\bar x(u)$ is called the
expected number of amino acids spent on abnormal proteins at the phenotypic mutation rate $u$, and
the inner series the mean number of nonfunctional proteins of gene $i$.

The source's version: Willensdorfer, Bürger and Nowak define $\bar x = \sum_i n_i \bar x_i$, with
$\bar x_i$ the expected value of the number $x_i$ of nonfunctional proteins of gene $i$, which
follows the negative binomial distribution $\mathrm{NB}(y_i, 1 - u_i)$ with
$u_i = 1 - (1 - u)^{n_i}$, for a phenotypic mutation rate $u > 0$.

## Sources

- M. Willensdorfer, R. Bürger and M. A. Nowak, *Phenotypic mutation rates and the abundance of abnormal proteins in yeast*, PLoS Comput. Biol. 3 (2007) e203 (the published version, read on the journal's site and on PubMed Central, PMC2082502), Results: "The Model" (p. 2060) for $u$ and $u_i$, and "Evolving Mutation Rates" (p. 2061) for the negative binomial law of $x_i$ and Equation (7).

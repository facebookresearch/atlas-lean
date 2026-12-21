# The equilibrium equations, and equilibria as constant solutions

Let $L \ge 1$ be the
number of loci of a block, let $s > 0$, $c \ge 0$ and $m$ be real numbers, the selective effect per
deleterious allele, the recombination rate between adjacent loci and the migration rate, and let
$P = (P(y))_{y \in \mathbb{N}}$ be real numbers. Then the constant family $P(y, t) = P(y)$ solves
the block-frequency equation, that is, for every time $t$ and every $1 \le y \le L$,

$$\frac{\partial P(y, t)}{\partial t} = -\bigl[s y + c (y - 1)\bigr] P(y, t)
+ 2 c \sum_{y' = y + 1}^{L} P(y', t) + m\, \delta_{y, L},$$

where $\delta_{y, L}$ is $1$ if $y = L$ and $0$ otherwise, if and only if $P$ is an equilibrium,
that is, the right side vanishes at every $1 \le y \le L$; and $P$ is an equilibrium if and only if

$$P(L) = \frac{m}{sL + c(L - 1)} \quad\text{and}\quad
\bigl[s y + c (y - 1)\bigr] P(y) = 2 c \sum_{y' = y + 1}^{L} P(y') \quad (1 \le y < L).$$

## Sources

- derived here, for equation (1) of C. Fraïsse and H. Sachdeva, *The rates of introgression and barriers to genetic exchange between hybridizing species: sex chromosomes vs autosomes*, Genetics 217 (2021) iyaa025, read in the version on PubMed Central (PMC8045713) (section "Autosomal introgression"), whose equilibrium is stated there as equation (4) (section "X-linked introgression").

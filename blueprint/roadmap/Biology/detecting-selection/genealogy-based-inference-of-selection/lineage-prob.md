# Tavaré's factor for the lineages of a class

Tavaré's formula for the probability that
$a$ lineages leave $b \ge 1$ ancestors after coalescent time $\Delta\tau$, written as in the
source (at $b = 0$ it is $1$, not a probability):

$$P(b \mid a) = \sum_{k=b}^{a} e^{-\binom k2 \Delta\tau}\,
  \frac{(2k-1)(-1)^{k-b}}{b!\,(k-b)!\,(k+b-1)} \prod_{l=0}^{k-1} \frac{(b+l)(a-l)}{a+l}.$$

## Sources

- A. J. Stern, P. R. Wilton and R. Nielsen, PLoS Genet. 15 (2019) e1008384, Materials and methods, Eq. (3).

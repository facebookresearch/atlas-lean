# Tabulated prediction for a symmetric diploid copying table

Use the [diploid copying prior](diploid-copying-prior.md) on ordered pairs of
$K\ge 1$ templates with switch probability $\rho\in[0,1]$. Let $v(i,j)=v(j,i)$
be the symmetric table of forward weights at a marker, including its emission.
The prediction at the next marker, before its emission, is

$$
B(a,b)=\sum_{i,j=1}^K v(i,j)P_\rho((i,j),(a,b)).
$$

Tabulate the $K$ row sums $m(i)=\sum_{j=1}^K v(i,j)$ and their sum
$S=\sum_{i=1}^K m(i)$ once. For every $a,b\in\{1,\ldots,K\}$,

$$
B(a,b)=(1-\rho)^2v(a,b)
  +\frac{\rho(1-\rho)}{K}\bigl(m(a)+m(b)\bigr)
  +\frac{\rho^2}{K^2}S.
$$

For the entire $K\times K$ output table this update, including the sums,
costs $O(K^2)$ real arithmetic operations instead of $O(K^4)$ for evaluating
the double sum separately at every ordered pair.

## Depends on

- [Diploid Li–Stephens copying prior](diploid-copying-prior.md)
- [Forward variables of a hidden Markov model](../../../ComputerScience/machine-learning/probabilistic-graphical-models/hidden-markov-models/forward.md)
- [Sum of the entries of a vector](../../../ComputerScience/machine-learning/probabilistic-graphical-models/hidden-markov-models/sum-vec.md)

## Proof depends on

- [Diploid Li–Stephens copying prior](diploid-copying-prior.md)
- [Collapse of the sum over predecessor haplotypes](sum-mul-trans.md)
- [One step of the tabulated forward algorithm](../../../ComputerScience/machine-learning/probabilistic-graphical-models/hidden-markov-models/forward-step.md)

## Sources

- Y. Li, C. J. Willer, J. Ding, P. Scheet and G. R. Abecasis, [*MaCH: Using Sequence and Genotype Data to Estimate Haplotypes and Unobserved Genotypes*](https://pmc.ncbi.nlm.nih.gov/articles/PMC3175618/), Genetic Epidemiology 34 (2010), 816–834, PMC author manuscript, Appendix, “Computational Efficiency”, “Transition Matrices” (both updates and the operation comparison; $v$ denotes the previous left weight times its emission, $m$ and $S$ the paper's $C(a)$ and $C$).

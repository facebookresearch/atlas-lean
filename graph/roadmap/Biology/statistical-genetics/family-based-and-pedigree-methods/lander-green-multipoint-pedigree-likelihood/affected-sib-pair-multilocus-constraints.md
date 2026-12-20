# Multilocus triangle constraints for affected sib pairs

In the [Dudoit–Speed model](affected-sib-pair-multilocus-model.md) assume G1, G2 and all three parts of M2. Let $B$ be the event that both sibs are affected and suppose $\Pr(B)>0$. Write $S_h=(P_h,M_h)$ for the indicators that the two sibs inherit the same paternal copy and the same maternal copy, respectively, at locus $h$.

Fix any locus $h$ and any configuration $s$ of the sharing indicators at all other loci. For $a,b\in\{0,1\}$ set

$$
w_{ab}(s)=\Pr(S_h=(a,b),\ S_{-h}=s\mid B).
$$

These are joint probabilities given affection, not probabilities conditional on $s$. Then

$$
\begin{aligned}
w_{00}(s)&\le w_{10}(s), & w_{00}(s)&\le w_{01}(s),\\
w_{10}(s)+w_{01}(s)&\le w_{00}(s)+w_{11}(s).
\end{aligned}
$$

Summing over $s$ gives the same inequalities for the marginal sharing indicators. In particular, for $z_i=\Pr(P_h+M_h=i\mid B)$ at each locus, $2z_0\le z_1\le 1/2$.

## Proof outline

For a full transmission array $x$ and ordered parental genotypes $g$ with joint parental law $q$, write $G_j(g,x)$ for child $j$'s multilocus genotype. By G1 and G2, the weight of $x$ given $B$ is proportional to

$$
\sum_g q(g) f(G_1(g,x)) f(G_2(g,x)).
$$

Keep the other loci's transmissions and parental genotypes fixed. Sum the two-child penetrance products over the labelings of the focal mating type. The comparisons against no sharing use M2a and M2b, respectively. The last comparison uses the product of the two mixed differences in M2c, with the two children's backgrounds. Averaging these inequalities with the mating-type weights and dividing by the common positive normalization preserves their direction.

## Depends on

- [Dudoit–Speed multilocus model for affected sib pairs](affected-sib-pair-multilocus-model.md)

## Proof depends on

None.

## Sources

- S. Dudoit and T. P. Speed, [*Triangle constraints for sib-pair identity by descent probabilities under a general multilocus model for disease susceptibility*](https://statistics.berkeley.edu/sites/default/files/tech-reports/527.pdf#page=20), Berkeley Statistics Technical Report 527 (July 1998), §3.1, Proposition 1, pp. 10–11; §5, pp. 17–18 and 20–22, Proposition 5, (15)–(20), Table 8 and proof. Locators refer to this open version of the [1999 chapter](https://doi.org/10.1007/978-1-4757-3103-3_10) (not read; unverified).

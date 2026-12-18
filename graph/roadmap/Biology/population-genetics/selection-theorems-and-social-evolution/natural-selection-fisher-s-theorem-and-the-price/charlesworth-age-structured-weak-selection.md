# Charlesworth's weak-selection theorem in age-structured populations

This node covers B. Charlesworth's fundamental weak-selection theorem (1970, 1980, 1994) for allele-frequency dynamics in an age-structured diploid population. Consider a randomly mating age-structured population where each genotype $ij$ has age-specific survival probabilities $l_{ij}(x)$ and fecundities $m_{ij}(x)$ whose intrinsic growth rate $r_{ij}$ solves the Euler–Lotka equation $\sum_x e^{-r_{ij} x} l_{ij}(x) m_{ij}(x) = 1$. Under weak selection ($|r_{ij} - r| = O(\varepsilon)$), after fast convergence to the stable age distribution and Hardy–Weinberg proportions, the reproductive-value-weighted allele frequency $\tilde{p}_i(t)$ evolves on the slow timescale according to

$$
\frac{d\tilde{p}_i}{dt} = \tilde{p}_i\,(r_i - \bar{r}) + O(\varepsilon^2), \qquad r_i = \sum_j \tilde{p}_j r_{ij}, \qquad \bar{r} = \sum_{i,j} \tilde{p}_i \tilde{p}_j r_{ij},
$$

and the invasion condition for a rare allele is governed by the sign of its marginal intrinsic rate of increase $r_i > \bar{r}$ (equivalently, its net reproductive number $R_0$ in stationary populations).

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Discrete-time diploid age-structured recursion with genotype-specific Leslie matrices and Fisher's reproductive values $v_x$.
2. Center-manifold / two-timescale reduction under weak selection $O(\varepsilon)$, establishing convergence of age-class allele frequencies to a common reproductive-value-weighted frequency $\tilde{p}_i$.
3. Proof that slow-timescale selection is governed to $O(\varepsilon^2)$ by the genotype Malthusian parameters $r_{ij}$ solving the Euler–Lotka equation.

## Sources

- B. Charlesworth, *Evolution in Age-Structured Populations*, 2nd ed., Cambridge University Press, Cambridge, 1994.
- B. Charlesworth, "Selection in populations with overlapping generations. I. The use of Malthusian parameters in population genetics", *Theoretical Population Biology* 1 (1970), 352–370.

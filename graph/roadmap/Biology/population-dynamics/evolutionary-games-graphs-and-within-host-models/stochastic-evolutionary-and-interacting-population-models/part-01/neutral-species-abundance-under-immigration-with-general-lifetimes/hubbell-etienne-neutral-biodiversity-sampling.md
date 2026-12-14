# Hubbell's neutral theory of biodiversity and Etienne's exact sampling formula

This node covers S. P. Hubbell's Unified Neutral Theory of Biodiversity and Biogeography (2001) and R. S. Etienne's exact sampling formula (2005) for a neutral local community coupled by immigration to a neutral metacommunity. Consider a local community of fixed size $J$ evolving by zero-sum ecological drift: at each step one individual dies uniformly at random and is replaced with probability $1 - m$ by the offspring of a local individual and with probability $m \in (0, 1]$ by an immigrant drawn from a metacommunity governed by the Ewens sampling formula with fundamental biodiversity parameter $\theta > 0$. Setting $I = m(J - 1)/(1 - m)$, Etienne proved that the exact stationary probability of observing a local sample of size $J$ with $S$ distinct species of abundances $(n_1, \dots, n_S)$ (and multiplicities $\phi_k$ of abundance $k$) is

$$
P(n_1, \dots, n_S \mid \theta, I, J) = \frac{J!}{\prod_{i=1}^S n_i \prod_{k=1}^J \phi_k!}\;\frac{\theta^S}{(I)_J}\;\sum_{A=S}^J K(D, A)\,\frac{I^A}{(\theta)_A},
$$

where $(x)_n = x(x+1)\cdots(x+n-1)$ is the Pochhammer symbol and $K(D, A) = \sum_{\sum a_i = A} \prod_{i=1}^S |s(n_i, a_i)|$ sums products of unsigned Stirling numbers of the first kind, recovering Ewens's formula as $m \to 1$ ($I \to \infty$).

## Depends on

- [Ewens sampling formula](../../../../../population-genetics/allelic-diversity-and-sampling-formulas/ewens-sampling-formula-and-the-chinese-restauran/ewens-prob.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Definition of Hubbell's local-community zero-sum Markov chain with immigration rate $m$ from an infinite-alleles Ewens($\theta$) metacommunity and its two-level coalescent (ancestor–immigration) dual.
2. Exact derivation of Etienne's sampling formula via summing over the unobserved number $A \in [S, J]$ of ancestral immigrant lineages and Stirling-number partitions within each species.
3. Limiting cases: convergence to the Ewens sampling formula as $m \to 1$ and monodominance as $m \to 0$, plus the Volkov–Banavar–Hubbell–Maritan expected species-abundance distribution.

## Sources

- S. P. Hubbell, *The Unified Neutral Theory of Biodiversity and Biogeography*, Monographs in Population Biology, Vol. 32, Princeton University Press, Princeton, 2001.
- R. S. Etienne, "A new sampling formula for neutral biodiversity", *Ecology Letters* 8 (2005), 253–260.

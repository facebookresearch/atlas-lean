# Nagylaki–Crow continuous selective models

Continuous-time selection equations with Malthusian parameters are widely used, but Nagylaki and Crow derived them from explicit demographic models and showed when they are valid, noting in particular that Hardy–Weinberg proportions need not hold in continuous time.

Let a diploid population reproduce continuously by random union of gametes with genotype-specific birth and death rates, let Malthusian fitnesses $m_{ij}$ be defined as birth minus death rates, and let selection be weak, $m_{ij} - m_{kl} = O(\epsilon)$ with $\epsilon > 0$ small.

**Theorem (Nagylaki and Crow, 1974).** Under the hypotheses above, the genotype frequencies converge at rate $O(1)$ to within $O(\epsilon)$ of Hardy–Weinberg proportions, after which allele frequencies satisfy

$$
\frac{dp_i}{dt} = p_i\big(m_i - \bar m\big) + O(\epsilon^2), \qquad m_i = \sum_j m_{ij}p_j,
$$

while for strong selection the deviation from Hardy–Weinberg proportions is of order the selection differences and the equation must be modified; discrete-generation models give the same leading-order dynamics with $m_{ij}$ replaced by $\log w_{ij}$.

## Depends on

- [Hardy–Weinberg proportions](../../hardy-weinberg-law/offspring-apply.md)

## Proof depends on

- [Hardy–Weinberg proportions](../../hardy-weinberg-law/offspring-apply.md)
- [One generation of diploid viability selection](../natural-selection-fisher-s-theorem-and-the-price/diploid-select.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Age-structured or continuous birth–death genotype model.
2. Derivation of Malthusian selection equations.
3. Departure from Hardy–Weinberg and error estimates.

## Sources

- [T. Nagylaki and J. F. Crow, *Continuous selective models*, Theor. Popul. Biol. 5 (1974), 257–283](https://doi.org/10.1016/0040-5809%2874%2990045-8)

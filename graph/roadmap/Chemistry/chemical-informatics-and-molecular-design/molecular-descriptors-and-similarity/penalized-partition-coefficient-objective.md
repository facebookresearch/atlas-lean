# Penalized partition-coefficient objective

Let $p,s$ be arbitrary real numbers and $r$ a nonnegative integer. With $p$ the supplied $\log P$ estimate, $s$ the synthetic accessibility score and $r$ the count of rings containing more than six atoms, the penalized octanol–water partition objective is the real number

$$
J(p,s,r) = p - s - r .
$$

The subtraction treats $r$ as a real number. The formula requires no molecular graph, no restriction on $s$ and no assumption that a molecule realizes the inputs.

## Remarks

The source's claims beyond the statement above.

For a molecule $m$, the source evaluates the objective at $p = \log P(m)$, $s = \mathrm{SAscore}(m)$ and $r = \mathrm{RingPenalty}(m)$, so that $J(m) = \log P(m) - \mathrm{SAscore}(m) - \mathrm{RingPenalty}(m)$, with $P$ the octanol–water partition coefficient. It notes that this score is maximized in an established benchmark of molecular design (Eq. 1 and the paragraph following it).

## Context

Undergraduate to graduate; a benchmark objective rather than a law of chemistry. Nigam, Pollice and Aspuru-Guzik use it as the fitness of their genetic algorithm, and it recurs across the inverse-design literature of this chapter. Elementary cases of the ring term have their own pages: [two seven-membered rings](ring-penalty-two-sevens.md), [a single eight-membered ring](ring-penalty-one-eight.md), [no ring larger than six](ring-penalty-eq-zero-iff.md) and [an acyclic molecule](ring-penalty-zero.md).

## Sources

- AkshatKumar Nigam, Robert Pollice and Alán Aspuru-Guzik, *Parallel tempered genetic algorithm guided by deep neural networks for inverse molecular design*, Digital Discovery 1 (2022) 390–404, Eq. 1 and the paragraph following it, which defines the ring penalty as the number of rings larger than six. DOI [10.1039/d2dd00003b](https://doi.org/10.1039/d2dd00003b), PMC9358752.

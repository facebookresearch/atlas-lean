# Ohta–Cockerham detrimental genes under partial selfing

Partial self-fertilisation exposes recessive deleterious alleles in homozygotes, so their equilibrium frequency and the mutation load fall as the selfing rate rises; Ohta and Cockerham derived these equilibria and the effect on a linked neutral locus.

Let a diploid hermaphrodite population self-fertilise with probability $S \in [0,1)$ and otherwise mate at random, with equilibrium inbreeding coefficient $F = S/(2 - S)$, and let a deleterious allele arise at rate $u > 0$ with homozygous effect $s \in (0,1]$ and dominance $h \in [0, 1/2]$, with effective dominance $h_e = h(1-F) + F > 0$ (that is, excluding $S = h = 0$).

**Theorem (Ohta and Cockerham, 1974).** Under the hypotheses above, at mutation–selection balance with $u/s \ll h_e^2$, the deleterious allele frequency and the mutation load are

$$
\hat q \approx \frac{u}{s\,h_e}, \qquad L \approx u\,\frac{2h(1-F) + F}{h(1-F) + F},
$$

so $\hat q$ decreases with $S$ and $L$ falls from $2u$ at $S = 0$ (with $h > 0$) toward $u$ as $F \to 1$. In the excluded case $S = h = 0$ the balance is $\hat q \approx \sqrt{u/s}$ with load $u$; the approximation is not uniform as $h_e \to 0$. Inbreeding depression declines with $S$, and a linked neutral locus experiences a reduced effective size.

## Depends on

- [Inbreeding coefficient under partial self-fertilization](../../inbreeding-and-regular-systems-of-mating/inbreeding-under-partial-selfing.md)
- [Viability selection in an inbred population](../../inbreeding-and-regular-systems-of-mating/selection-under-inbreeding.md)

## Proof depends on

- [Inbreeding coefficient under partial self-fertilization](../../inbreeding-and-regular-systems-of-mating/inbreeding-under-partial-selfing.md)
- [Viability selection in an inbred population](../../inbreeding-and-regular-systems-of-mating/selection-under-inbreeding.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Genotype frequencies under partial selfing and viability selection in an inbred population.
2. Mutation–selection balance with effective dominance $h(1-F) + F$ and the load.
3. The completely recessive outcrossing case and effects on a linked neutral locus.

## Sources

- [T. Ohta and C. C. Cockerham, *Detrimental genes with partial selfing and effects on a neutral locus*, Genet. Res. 23 (1974), 191–200](https://doi.org/10.1017/s0016672300014816)

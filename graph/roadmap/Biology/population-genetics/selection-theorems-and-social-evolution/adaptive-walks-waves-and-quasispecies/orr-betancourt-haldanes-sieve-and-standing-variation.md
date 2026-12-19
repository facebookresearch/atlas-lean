# Orr–Betancourt theorem on Haldane's sieve and adaptation from standing variation

New beneficial mutations fix with probability about $2hs$, so adaptation from new mutations is biased toward dominant alleles (Haldane's sieve); Orr and Betancourt showed that from standing variation held at mutation–selection balance the fixation probability is nearly independent of dominance and the sieve disappears.

Let a diploid population of size $N$ carry an allele that was deleterious before an environmental change, held at mutation–selection balance with frequency $q_0 \approx u/(h_d s_d)$, and after the change beneficial with selective advantage $s > 0$ and dominance $h \in (0,1]$; assume $Ns \gg 1$ and that the beneficial and former deleterious dominances coincide ($h_d = h$).

**Theorem (Orr and Betancourt, 2001).** Under the hypotheses above, a single new mutation fixes with probability approximately $2hs$, while the probability that adaptation occurs from the standing copies is approximately

$$
P_{\mathrm{sv}} \approx 1 - \exp\Big(-4Nhs\,\frac{u}{h\,s_d}\Big) = 1 - \exp\Big(-\frac{4Nus}{s_d}\Big),
$$

which does not depend on $h$; dominance cancels because more recessive alleles are both more frequent in the standing variation and less likely to fix per copy, so Haldane's sieve does not operate on standing variation.

## Depends on

- [Kimura's fixation probability](../../diffusion-theory/wright-fisher-diffusion/kimura-fixation.md)

## Proof depends on

- [Kimura's fixation probability](../../diffusion-theory/wright-fisher-diffusion/kimura-fixation.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Fixation probability of a new mutation with dominance h.
2. Standing frequency at mutation–selection balance.
3. Fixation from standing variation and loss of dominance dependence.

## Sources

- [H. A. Orr and A. J. Betancourt, *Haldane's sieve and adaptation from the standing genetic variation*, Genetics 157 (2001), 875–884](https://doi.org/10.1093/genetics/157.2.875)

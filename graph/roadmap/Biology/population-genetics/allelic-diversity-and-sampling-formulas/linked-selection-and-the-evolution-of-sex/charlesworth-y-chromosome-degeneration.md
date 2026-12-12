# Charlesworth's model of Y-chromosome degeneration and dosage compensation

On a non-recombining Y chromosome partially recessive deleterious mutations are sheltered by the X and are fixed by drift far faster than on the X, so Y-linked gene activity decays; this decay then selects for increased expression of X-linked genes in males, giving dosage compensation.

Let a population of $N$ males carry a non-recombining Y chromosome with many loci, each subject to deleterious mutation at rate $u$ with heterozygous selection coefficient $hs$ ($0 < h < 1$, $0 < s \le 1$) in XY males, the X homolog carrying the wild-type allele; let the Y effective size be $N_Y \le N$ and selection on Y alleles act only through the heterozygous effect.

**Theorem (Charlesworth, 1978).** Under the hypotheses above, a Y-linked deleterious allele behaves as a haploid allele with selection coefficient $-hs$ in a population of effective size $N_Y$, so its fixation probability is that of Kimura's formula, and the rate of fixation per locus is

$$
k_Y = N_Y u\,\frac{1 - e^{2hs}}{1 - e^{2N_Y hs}},
$$

which is negligible when $N_Y hs \gg 1$ but approaches the neutral rate $u$ when $N_Y hs \lesssim 1$; since masking makes $hs$ small and the lack of recombination reduces $N_Y$, Y-linked loci degenerate, and modifiers raising X expression in males are then favoured.

## Depends on

- [Kimura's fixation probability](../../diffusion-theory/wright-fisher-diffusion/kimura-fixation.md)

## Proof depends on

- [Kimura's fixation probability](../../diffusion-theory/wright-fisher-diffusion/kimura-fixation.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Hemizygous-masked selection on Y-linked alleles.
2. Fixation of partially recessive deleterious alleles on a non-recombining chromosome.
3. Selection for dosage compensation on the X.

## Sources

- [B. Charlesworth, *Model for evolution of Y chromosomes and dosage compensation*, Proc. Natl. Acad. Sci. USA 75 (1978), 5618–5622](https://doi.org/10.1073/pnas.75.11.5618)

# Observed prevalence after pooling two site-visits

Pooling by union preserves the full list of recorded families but need not preserve the fraction of rows recording a particular family. The numerator loses one exactly when both pooled rows recorded it.

Let $S_1,\ldots,S_N$ be finite sets of recorded labels from a common catalog, $N\ge2$, and let $d_f$ count the rows containing label $f$. Replace two distinct indexed rows $a,b$ by one row $S_a\cup S_b$, keeping all other rows. For every label $f$, the resulting observed prevalence is

$$
\frac{d_f-\mathbf 1_{\{f\in S_a\cap S_b\}}}{N-1}.
$$

Here the indicator is one if the membership condition holds and zero otherwise. The union of all rows is unchanged. This is a change in the observational unit, not a correction for missing detections.

## Why the count changes

A family that occurred in neither, one or both of the original rows contributes zero, one or two to the old numerator, respectively. Its new contribution is zero, one or one. All other rows contribute as before. The denominator loses one regardless of the label. Membership in the pooled union means exactly membership in at least one original row.

## Exercise

Pool $\{u,v\}$ and $\{v,w\}$ in a three-row collection with remaining row $\{v,x\}$. The fraction for u rises from $1/3$ to $1/2$; the fraction for v stays one. If pooling meant intersection instead, u would vanish from the pooled row, so the stated rule would fail.

## Expansion

Statement prerequisites:

- [Family presence and frequency in a finite collection](../../bioinformatics/sequencing-and-genome-assembly/variant-edges-in-bidirected-pangenome-graphs/metagenomics-pan-genomes-and-variant-calling/pan-genome-and-core-genome-curves/pan-and-core-genome-size-curves.md)

Proof prerequisites:

- [Family presence and frequency in a finite collection](../../bioinformatics/sequencing-and-genome-assembly/variant-edges-in-bidirected-pangenome-graphs/metagenomics-pan-genomes-and-variant-calling/pan-genome-and-core-genome-curves/pan-and-core-genome-size-curves.md)

## Sources

- Colwell et al. (2012), [“Sample-based incidence data” and the definition of the incidence reference sample](https://www.uvm.edu/~ngotelli/manuscriptpdfs/Colwell_et_al_2012_JPE.pdf), count the sampling units in which a label is recorded.
- Levin, *Discrete Mathematics: An Open Introduction*, [“Additive and Multiplicative Principles,” subsection “Principle of Inclusion/Exclusion”](https://discrete.openmathbooks.org/dmoi2/sec_counting-addmult.html). Apply its two-set identity to membership in the two rows. Pooling here means union of *records*.

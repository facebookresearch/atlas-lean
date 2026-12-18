# Mandel's stability criterion at a sex-linked locus

At an X-linked locus females are diploid and males hemizygous, so female heterozygote advantage alone does not guarantee polymorphism; Mandel gave the necessary and sufficient condition for a stable polymorphism at a sex-linked locus with arbitrary female and male viabilities.

Let an X-linked diallelic locus have female genotype viabilities $u_{AA}, u_{Aa}, u_{aa} > 0$ and male hemizygote viabilities $v_A, v_a > 0$, with random mating, discrete generations and allele frequencies $p_f, p_m$ in females and males.

**Theorem (Mandel, 1959).** Under the hypotheses above, both alleles are protected (each increases when rare), and hence a stable polymorphism exists, if and only if

$$
\frac{u_{Aa}}{u_{AA}}\Big(1 + \frac{v_a}{v_A}\Big) > 2 \quad\text{and}\quad \frac{u_{Aa}}{u_{aa}}\Big(1 + \frac{v_A}{v_a}\Big) > 2,
$$

the first condition being the spectral-radius criterion for the linearised recursion $(q_f, q_m) \mapsto \big(\tfrac{u_{Aa}}{2u_{AA}}(q_f + q_m),\ \tfrac{v_a}{v_A}q_f\big)$ of the rare allele $a$, and the second its analogue for $A$; in particular a protected polymorphism can arise from opposing selection in the two sexes even without female overdominance, and female overdominance can fail to maintain variation if male selection is strong.

## Depends on

None.

## Proof depends on

- [Each generation multiplies the sex difference by minus one half](../../unequal-allele-frequencies-in-the-sexes-and-x-li/sub-step.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. X-linked recursion for female and male allele frequencies.
2. Linearisation at the boundaries.
3. Necessary and sufficient protected-polymorphism conditions.

## Sources

- [S. P. H. Mandel, *Stable equilibrium at a sex-linked locus*, Nature 183 (1959), 1347–1348](https://doi.org/10.1038/1831347a0)

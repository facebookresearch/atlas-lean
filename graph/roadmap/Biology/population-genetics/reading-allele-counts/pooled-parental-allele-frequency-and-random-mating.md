# When pooled parental allele counts match the offspring frequency

**Lemma (Felsenstein, Section I.8, equations (I-30)–(I-31) and pp. 16–17).** At an autosomal biallelic locus, let $N_f$ and $N_m$ be positive integer counts of diploid female and male parents, respectively. Let $p_f, p_m \in [0,1]$ be the respective parental frequencies of allele $A$, with $p_f \ne p_m$. Under the [offspring genotype law with separate sexes](../unequal-allele-frequencies-in-the-sexes-and-x-li/offspring.md), an offspring receives one female gamete and one male gamete, drawn independently, with respective probabilities $p_f$ and $p_m$ of carrying $A$. Let $p_{\mathrm{off}}$ be the probability that a uniformly chosen one of these two allele copies is $A$. The frequency obtained by pooling all parental allele copies is

$$p_{\mathrm{pool}} = \frac{2N_f p_f + 2N_m p_m}{2(N_f + N_m)} = \frac{N_f p_f + N_m p_m}{N_f + N_m}.$$

Then $p_{\mathrm{pool}} = p_{\mathrm{off}}$ if and only if $N_f = N_m$.

## Proof

The [offspring allele-frequency formula](../unequal-allele-frequencies-in-the-sexes-and-x-li/gamete-offspring-true-to-real.md) gives $p_{\mathrm{off}} = (p_f+p_m)/2$. Subtracting this mean from the pooled frequency gives

$$p_{\mathrm{pool}} - \frac{p_f+p_m}{2} = \frac{N_f-N_m}{2(N_f+N_m)}(p_f-p_m).$$

Since $N_f+N_m>0$ and $p_f-p_m\ne 0$, the right-hand side vanishes exactly when $N_f=N_m$.

## Depends on

- [Offspring genotype law with separate sexes](../unequal-allele-frequencies-in-the-sexes-and-x-li/offspring.md)

## Proof depends on

- [Biallelic offspring allele frequency is the average of the sexes](../unequal-allele-frequencies-in-the-sexes-and-x-li/gamete-offspring-true-to-real.md)

## Sources

- J. Felsenstein, *Theoretical Evolutionary Genetics* (December 2019), Section I.8, Table 1.2 and equations (I-30)–(I-31), p. 16, and the discussion of weighting the two sexes on p. 17, <https://felsenst.github.io/pgbook/pgbook.pdf>.

# Effective population size with separate sexes

In each generation a diploid population has $N_f$ females and $N_m$ males, where $N_f$ and $N_m$
are positive integers. For each offspring, choose a mother uniformly among the females and a
father uniformly among the males. At an autosomal locus the offspring receives one gene copy
from each parent, with probability $1/2$ for either copy. Sample one copy uniformly from each
of two distinct offspring. All choices are independent.

Let $c$ be the probability that both samples come from the same parental gene copy,
and let $N^* = 1/(2c)$ be the effective size. Felsenstein's formulas are

$$c = \frac{1}{8}\Bigl(\frac{1}{N_f} + \frac{1}{N_m}\Bigr) = \frac{1}{2N^*}$$

and

$$N^* = \frac{4 N_f N_m}{N_f + N_m}.$$

## Sources

- J. Felsenstein, *Theoretical Evolutionary Genetics* (GENOME 562 course text, University of Washington, version of December 2019), <https://felsenst.github.io/pgbook/pgbook.pdf>, Section VI.6, "Separate sexes", equations (VI-33)–(VI-35), pp. 266–267 (not read; unverified).

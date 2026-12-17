# Haplotype support can only shrink at zero recombination

Consider the finite two-locus haploid Wright–Fisher chain with no mutation, recombination fraction $r=0$, and integer population size $M\ge 1$. Let $H=\{AB,Ab,aB,ab\}$ be the haplotype set, with distinct alleles $A,a$ at the first locus and distinct alleles $B,b$ at the second. For each $h\in H$, let $w_h>0$ be its fitness and $X_t(h)$ its count at generation $t\in\mathbb Z_{\ge 0}$. Start from any deterministic vector of nonnegative integer counts summing to $M$. Given $X_t=n$, the $M$ offspring independently sample haplotypes, each with probability $n_hw_h/\sum_{j\in H}n_jw_j$ of sampling $h$, since $r=0$. Put $S_t=\{h\in H:X_t(h)>0\}$. With probability one,

$$
S_t\subseteq S_s\qquad\text{for every }s,t\in\mathbb Z_{\ge 0}\text{ with }s\le t.
$$

## Depends on

- [A finite haploid selection–recombination Wright–Fisher chain](two-locus-finite-wright-fisher-with-selection-an.md)

## Proof depends on

None.

## Sources

- J. Felsenstein, Theoretical Evolutionary Genetics, University of Washington (December 2019 edition), https://felsenst.github.io/pgbook/pgbook.pdf, Section VIII.2, equations (VIII-5)–(VIII-6), p. 360; Section VIII.8, discussion of Muller’s ratchet and the Fisher–Muller argument, p. 397.

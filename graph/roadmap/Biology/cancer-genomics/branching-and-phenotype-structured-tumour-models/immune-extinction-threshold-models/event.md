# Events of the immunotherapy model

A cancer cell `(g, p)` divides clonally (`birth`),
gives birth to a mutant `(g', p')` (`mutation`), dies naturally or by competition (`death`), is
killed by a T cell of type `z` (`kill`), or switches its phenotype to `p'` without changing its
genotype (`switch`); a T cell of type `z` divides naturally (`tcellBirth`), dies
(`tcellDeath`), or divides after meeting a cancer cell `(g, p)` (`stimulation`); a cytokine of
type `w` decays (`decay`).

## Sources

- Baar et al. (2016), Section 2.2, the clocks of the dynamics and the generator (2.3) (numbering of the preprint arXiv:1505.00452v3).

# Castillo-Chavez–Huang–Li competitive exclusion in gonorrhea models

In a heterosexual population where two strains of a sexually transmitted infection compete without recovery to immunity, the strain with the larger reproduction number, a geometric mean of its female-to-male and male-to-female numbers, excludes the other, and coexistence requires equal numbers.

Let females and males have constant sizes $N_f,N_m>0$ and turnover rates $\mu_f,\mu_m>0$, and let strain $i\in\{1,2\}$ cause SIS infection with recovery rates $\gamma_{fi},\gamma_{mi}>0$ and cross-sex transmission rates $\beta_{fi},\beta_{mi}>0$ (no coinfection, no superinfection). Define the sex-specific numbers $R_{fi}=\beta_{fi}/(\gamma_{mi}+\mu_m)$ (female-to-male) and $R_{mi}=\beta_{mi}/(\gamma_{fi}+\mu_f)$ (male-to-female), and

**Theorem (Castillo-Chavez, Huang and Li, 1996).** Under the hypotheses above, with strain reproduction numbers given below, if $R_1>\max(1,R_2)$ then every solution with strain $1$ initially present in both sexes converges to the equilibrium at which only strain $1$ is endemic; if $\max(R_1,R_2)\le 1$ both strains die out:

$$
R_i=\sqrt{R_{fi}\,R_{mi}},\qquad i\in\{1,2\}.
$$

Coexistence equilibria exist only in the nongeneric case $R_1=R_2>1$, where they form a curve; the proof uses the theory of monotone (cooperative after a sign change) systems and asymptotically autonomous limiting systems.

## Depends on

None.

## Proof depends on

- [$R_0$ as a threshold for the linearized infected subsystem](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/is-hurwitz-sub-iff-r0-lt-one.md)
- [Perron root of an irreducible Metzler matrix](../../../../LinearAlgebra/special-matrices/m-matrices-and-hurwitz-stability/exists-perron.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Two-sex two-strain SIS model, invariant region and the next-generation matrix giving $R_i$ as a geometric mean.
2. Single-strain endemic equilibria and their stability; monotonicity of the competitive system.
3. Global competitive exclusion via limiting systems and the degenerate equal-$R$ case.

## Sources

- [C. Castillo-Chavez, W. Huang and J. Li, *Competitive Exclusion in Gonorrhea Models and Other Sexually Transmitted Diseases*, SIAM Journal on Applied Mathematics 56 (1996), 494-508](https://doi.org/10.1137/S003613999325419X)

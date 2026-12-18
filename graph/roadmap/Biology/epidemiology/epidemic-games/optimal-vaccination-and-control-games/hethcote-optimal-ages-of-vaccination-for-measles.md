# Hethcote's optimal ages of vaccination for measles

Under proportionate mixing, vaccinating a fraction $f$ of each cohort at age $A$ lowers $R_0$ to $R_0(1-f\,e(A)W(A))$, where $e(A)$ is seroconversion probability and $W(A)$ the transmission weight of ages above $A$; with maternal antibodies blocking seroconversion at birth the optimal age is positive.

Let an age-structured measles model with proportionate mixing in a stationary population have basic reproduction number $R_0>1$, and let $w\ge 0$ be the normalized density over age of the contribution of susceptibles to the next-generation operator, $\int_0^\infty w(a)\,da=1$, with $W(A)=\int_A^\infty w(a)\,da$. Vaccination of a fraction $f\in(0,1]$ of each cohort at age $A\ge 0$ seroconverts with probability $e(A)\in[0,1]$, a continuous function with $e(0)=0$ (maternal antibodies) and $e(A)>0$ for $A>0$; a second dose at age $A_2>A_1$ seroconverts with probability $e(A_2)$, independently, among first-dose recipients who did not seroconvert.

**Theorem (Hethcote, 1988).** Under the hypotheses above, the reproduction number after one dose at age $A$ is

$$
R_v(A)=R_0\bigl(1-f\,e(A)\,W(A)\bigr),
$$

a continuous function attaining its minimum at some $A^*$ with $A^*>0$ whenever $W$ is positive near $0$, since $R_v(0)=R_0$; one-dose eradication is possible if and only if $\max_Af\,e(A)W(A)\ge 1-1/R_0$, and a two-dose schedule gives $R_0\bigl(1-fe(A_1)W(A_1)-f(1-e(A_1))e(A_2)W(A_2)\bigr)\le R_v(A_1)$, with strict inequality when $e(A_1)<1$, $e(A_2)>0$ and $W(A_2)>0$.

## Depends on

None.

## Proof depends on

- [$R_0$ as a threshold for the linearized infected subsystem](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/is-hurwitz-sub-iff-r0-lt-one.md)
- [Intermediate value theorem](../../../../Analysis/real-functions/continuity-and-functional-equations/intermediate-value-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Age-structured model with maternal immunity and the proportionate-mixing next-generation operator.
2. Reproduction number after vaccination at one age and minimization over the vaccination age.
3. Two-dose schedules and the condition for strict improvement.

## Sources

- [H. W. Hethcote, *Optimal ages of vaccination for measles*, Mathematical Biosciences 89 (1988), 29-52](https://doi.org/10.1016/0025-5564(88)90111-3)

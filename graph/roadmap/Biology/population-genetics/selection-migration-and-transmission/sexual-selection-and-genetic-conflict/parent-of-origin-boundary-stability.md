# Boundary stability with parent-of-origin effects on viability

Consider a deterministic model of one autosomal locus with two alleles
$A_1,A_2$ and discrete, nonoverlapping generations. A heterozygote's viability
can depend on which parent supplied $A_1$. Let $p_f,p_m\in[0,1]$ be the
frequencies of $A_1$ in female and male gametes, respectively, and set
$q_s=1-p_s$ for $s\in\{f,m\}$. Gametes unite independently, and offspring
sex is independent of genotype before selection.

Write the maternal allele first. In sex $s$, the ordered genotypes
$A_1A_1,A_1A_2,A_2A_1,A_2A_2$ have constant positive relative viabilities
$w_{s1},u_s,v_s,w_{s3}$, respectively. Within each sex, weight the four
genotype frequencies by these viabilities and normalize to sum to one.
Each survivor contributes equally within its sex and transmits either allele
copy with probability $1/2$, without mutation.

Then the next gamete frequencies are given by $T(p_f,p_m)=(p_f',p_m')$,
where

$$H_s=u_s p_f q_m+v_s q_f p_m,\qquad
p_s'=\frac{w_{s1}p_f p_m+H_s/2}{w_{s1}p_f p_m+H_s+w_{s3}q_f q_m}.$$

The map preserves $[0,1]^2$ and fixes $z_0=(0,0)$ and $z_1=(1,1)$.
With both rows and columns ordered as $(f,m)$, the Jacobians $J_i=DT(z_i)$ are

$$J_0=\frac12\begin{pmatrix}
u_f/w_{f3}&v_f/w_{f3}\\
u_m/w_{m3}&v_m/w_{m3}
\end{pmatrix},\qquad
J_1=\frac12\begin{pmatrix}
v_f/w_{f1}&u_f/w_{f1}\\
v_m/w_{m1}&u_m/w_{m1}
\end{pmatrix}.$$

For $i\in\{0,1\}$, let $(a,b)$ and $(c,d)$ be the rows of $J_i$.
Its spectral radius is

$$\rho_i=\frac{a+d+\sqrt{(a-d)^2+4bc}}{2}.$$

Use the [two-sex boundary theorem's definitions of stability on the square](../../unequal-allele-frequencies-in-the-sexes-and-x-li/stability-of-the-monomorphic-states-under-differential-viability-in-the-two-sexes.md).
The state $z_i$ is locally asymptotically stable if $\rho_i<1$ and unstable
if $\rho_i>1$. The test makes no assertion for $\rho_i=1$. When
$u_s=v_s=w_{s2}$ in each sex, $\rho_0$ and $\rho_1$ equal that theorem's
multipliers $\lambda_0$ and $\lambda_1$, respectively.

## Depends on

- [Selection map applied to the four ordered types](../../selection-theorems-and-social-evolution/natural-selection-fisher-s-theorem-and-the-price/select.md)
- [Law of a random gamete](../../hardy-weinberg-law/gamete.md)
- [Stability of the monomorphic states under differential viability selection in the two sexes](../../unequal-allele-frequencies-in-the-sexes-and-x-li/stability-of-the-monomorphic-states-under-differential-viability-in-the-two-sexes.md)

## Proof depends on

- [Random union of a female and a male gamete](../../unequal-allele-frequencies-in-the-sexes-and-x-li/bind-map-prod-mk-apply.md)
- [Gamete law equals the allele frequency](../../hardy-weinberg-law/gamete-apply.md)

## Expansion

Separate the ordered-genotype recurrence, the two Jacobian formulas and the
strict stability test for a corner of the square with an entrywise positive
Jacobian in inward coordinates.

## Sources

- The [two-sex boundary theorem](../../unequal-allele-frequencies-in-the-sexes-and-x-li/stability-of-the-monomorphic-states-under-differential-viability-in-the-two-sexes.md), statement, supplies the coordinates, homozygote indices and stability conventions. The [random union law](../../unequal-allele-frequencies-in-the-sexes-and-x-li/bind-map-prod-mk-apply.md) orders genotypes maternal allele first.
- The model allows separate viabilities for the two orders of a heterozygote. Its recurrence, Jacobians and strict stability test are derived here.

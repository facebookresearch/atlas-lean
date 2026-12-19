# Transfer-matrix identity and eigenvalues for the Zimm–Bragg model

The Zimm–Bragg partition function equals the bilinear matrix power $(1\;0) M(s, \sigma)^n (1\;1)^{\mathsf T}$, and the transfer matrix $M(s, \sigma)$ has characteristic polynomial $\lambda^2 - (1 + s)\lambda + s(1 - \sigma)$ with eigenvalues $\lambda_\pm = \frac{1}{2}(1 + s \pm \sqrt{(1 - s)^2 + 4\sigma s})$.

**Setting.** Work in the [Zimm–Bragg model of the helix–coil transition](zimm-bragg-helix-coil-model.md) with chain length $n \ge 1$, parameters $s > 0$ and $\sigma > 0$, partition function $q(n; s, \sigma)$, and transfer matrix $M(s, \sigma) = \begin{pmatrix} 1 & \sigma s \\ 1 & s \end{pmatrix}$.

**Lemma.**

1. *Transfer-matrix representation.* For every integer $n \ge 1$,

    $$
    q(n; s, \sigma) = \begin{pmatrix} 1 & 0 \end{pmatrix} M(s, \sigma)^n \begin{pmatrix} 1 \\ 1 \end{pmatrix}.
    $$

2. *Characteristic polynomial and eigenvalues.* The characteristic polynomial of $M(s, \sigma)$ is $\chi(\lambda) = \lambda^2 - (1 + s)\lambda + s(1 - \sigma)$, and its two eigenvalues are

    $$
    \lambda_\pm(s, \sigma) = \frac{1 + s \pm \sqrt{(1 - s)^2 + 4\sigma s}}{2},
    $$

    with dominant (largest) eigenvalue $\lambda_+(s, \sigma)$.

## Depends on

- [Zimm–Bragg model of the helix–coil transition](zimm-bragg-helix-coil-model.md)

## Proof depends on

- [Zimm–Bragg model of the helix–coil transition](zimm-bragg-helix-coil-model.md)

## Sources

- J. Seelig and A. Seelig, "Protein Unfolding—Thermodynamic Perspectives and Unfolding Models", *International Journal of Molecular Sciences* 24(6) (2023), 5457, <https://doi.org/10.3390/ijms24065457> (PMC10049513): section "2.2.2. Statistical-Mechanical Models", part (c), Eq. (29) (open-boundary Zimm–Bragg transfer-matrix partition function).
- A. Badasyan, "System Size Dependence in the Zimm–Bragg Model: Partition Function Limits, Transition Temperature and Interval", *Polymers* 13(12) (2021), 1985, <https://doi.org/10.3390/polym13121985> (PMC8235631): section "2.2. Mapping the Potts-Like Spin Language to Zimm–Bragg Model", Eqs. (11)–(12) (characteristic polynomial and eigenvalues $\lambda_{1,2}$).
- J. Schreck and J.-M. Yuan, "Statistical Mechanical Treatments of Protein Amyloid Formation", *International Journal of Molecular Sciences* 14(9) (2013), 17420–17452, <https://doi.org/10.3390/ijms140917420> (PMC3794734): section "3.1. Partition Function for Helix-Coil Transitions in Proteins", Eqs. (2)–(5) (transfer-matrix factorization and dominant eigenvalue $\lambda_1 = \lambda_+$).
- A. Tokmakoff, *Concepts in Biophysical Chemistry* (graduate lecture notes, page modified 2025-02-11), Section 18.1 "Helix–Coil Transition" (<https://chem.libretexts.org/Bookshelves/Biological_Chemistry/Concepts_in_Biophysical_Chemistry_%28Tokmakoff%29/05:_Cooperativity/18:_Cooperativity/18.01:_HelixCoil_Transition>): subsection "Multiple stretches" (transfer-matrix identity $q(n) = (1\;0) M^n (1\;1)^{\mathsf T}$ against the combinatorial sum).

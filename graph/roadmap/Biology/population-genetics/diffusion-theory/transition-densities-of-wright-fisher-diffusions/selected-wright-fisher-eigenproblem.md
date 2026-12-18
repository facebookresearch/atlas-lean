# Differential eigenvalue problem for the selected Wright–Fisher generator

Use the simplex $\Delta$, backward differential expression $\mathcal L$, positive mutation parameters $\theta$, and mean fitness $F$ of the multi-allelic Wright–Fisher model with diploid selection. On the interior of $\Delta$ set $\Pi(x)=e^{F(x)}\prod_{i=1}^{K}x_i^{\theta_i-1}$. Use the real Hilbert space $H=L^2(\Delta,\Pi(x)\,dx)$ with inner product $\langle f,g\rangle_H=\int_\Delta f(x)g(x)\Pi(x)\,dx$, where $dx$ is Lebesgue measure in the first $K-1$ coordinates. The weight need not be normalized. Specify a symmetric realization $A:D\to H$ of $\mathcal L$, with $D$ a dense linear subspace of $H$. This means that $Af$ agrees with $\mathcal L f$ in the sense of distributions on the interior for every $f\in D$, and that $\langle Af,g\rangle_H=\langle f,Ag\rangle_H$ for all $f,g\in D$. The eigenvalue problem below is parameterized by the choice of symmetric realization $(A,D)$ and does not itself prescribe boundary conditions or identify the domain of the diffusion generator. For the specified realization, the problem is to find $\Lambda\in\mathbb R$ and $B\in D\setminus\{0\}$ such that

$$
AB=-\Lambda B
$$

in $H$. The eigenvalue of $A$ is $-\Lambda$.

## Depends on

- [Multi-allelic Wright–Fisher generator with diploid selection](multi-allele-selection-generator.md)

## Proof depends on

None.

## Sources

- M. Steinrücken, Y. X. R. Wang and Y. S. Song, "An explicit transition density expansion for a multi-allelic Wright–Fisher diffusion with general diploid selection", Theoretical Population Biology 83 (2013), 1–14, doi:10.1016/j.tpb.2012.10.006, Section 2.1 (generator domain), Section 2.2 (symmetry and equation (5)), and Section 4, equations (20)–(21).

# Total variation bound for truncating homogeneous CLWE

Let $n$ and $k$ be positive integers, $w\in\mathbb{R}^n$ a Euclidean unit vector, $0<\beta<1$, and $\gamma\ge 1$. Set $s=\sqrt{\beta^2+\gamma^2}$. For the homogeneous CLWE law $H_{w,\beta,\gamma}$, let $H^{(k)}$ be the mixture obtained by keeping the components with integer indices $-k\le j\le k$ and renormalizing their weights. Explicitly, the weight of component $j$ is $\exp(-\pi j^2/s^2)/\sum_{i=-k}^k\exp(-\pi i^2/s^2)$. Its Gaussian has mean $(\gamma j/s^2)w$ and covariance $\bigl(I_n-ww^{\mathsf T}+(\beta/s)^2ww^{\mathsf T}\bigr)/(2\pi)$, where $I_n$ is the identity matrix and $ww^{\mathsf T}$ is the orthogonal projection onto the line spanned by $w$. Then

$$
\Delta(H_{w,\beta,\gamma},H^{(k)})\le 2\exp\!\left(-\frac{\pi k^2}{\beta^2+\gamma^2}\right).
$$

## Depends on

- [Homogeneous continuous learning with errors (hCLWE)](homogeneous-continuous-lwe.md)
- [Total variation distance between finite measures](../../../Probability/convergence-of-measures/total-variation-distance/total-variation-dist.md)

## Proof depends on

None.

## Sources

- Joan Bruna, Oded Regev, Min Jae Song, Yi Tang, "Continuous LWE", ACM STOC (2021), arXiv:2005.09595v2, Section 5, Claim 5.4, p. 19.
- Aparna Gupte, Neekon Vafa, Vinod Vaikuntanathan, "Continuous LWE is as Hard as LWE & Applications to Learning Gaussian Mixtures", IEEE FOCS (2022), arXiv:2204.02550v3, Definition 8 and equation (2), p. 12.

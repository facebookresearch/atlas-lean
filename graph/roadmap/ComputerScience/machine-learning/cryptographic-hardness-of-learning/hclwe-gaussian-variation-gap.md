# Total variation gap between homogeneous CLWE and a Gaussian

Let $n\ge 1$ be an integer, $w\in\mathbb{R}^n$ a Euclidean unit vector, $0<\beta<1/32$, and $\gamma\ge 1$. Write $H_{w,\beta,\gamma}$ for the homogeneous CLWE law and $D_{\mathbb{R}^n}$ for the law with Lebesgue density $x\mapsto \exp(-\pi\lVert x\rVert^2)$, where $\lVert\cdot\rVert$ is the Euclidean norm. Their total variation distance satisfies

$$
\Delta(H_{w,\beta,\gamma},D_{\mathbb{R}^n})>\tfrac12.
$$

## Depends on

- [Homogeneous continuous learning with errors (hCLWE)](homogeneous-continuous-lwe.md)
- [Total variation distance between finite measures](../../../Probability/convergence-of-measures/total-variation-distance/total-variation-dist.md)

## Proof depends on

- [Triangle inequality for total variation distance](../../../Probability/convergence-of-measures/total-variation-distance/total-variation-dist-triangle.md)

## Sources

- Joan Bruna, Oded Regev, Min Jae Song, Yi Tang, "Continuous LWE", ACM STOC (2021), arXiv:2005.09595v2, Section 5, Claim 5.3, pp. 18–19.

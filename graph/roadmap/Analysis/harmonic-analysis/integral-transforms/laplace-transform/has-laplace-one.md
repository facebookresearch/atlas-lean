# Laplace transform of the constant unit signal

Let $s$ be a complex number with $\operatorname{Re}s>0$. The one-sided Laplace transform of the constant signal $t\mapsto 1$ on the real line converges absolutely and has value

$$
\mathcal L 1(s)=\int_0^\infty e^{-st}\,dt=\frac{1}{s}.
$$

## Sources

- ATLAS, [hasLaplace_one](https://github.com/facebookresearch/atlas-lean/blob/ea4b1150aaaedd15dad8883453309f33df9bb057/library/MathlibExt/Analysis/LaplaceTransform/BasicProperties.lean#L165-L174), for the stated result.
- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), 6th ed., version 6.12 (11 December 2026), §6.1.1, Example 6.1.1, p. 294, for the real scalar case.

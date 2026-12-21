# Three-month optimal growth on the unstable and neutral ENSO modes

Samelson and Tziperman study disturbances along a Cane–Zebiak cycle with the background climate held at July. They rescale zonal wind, sea surface temperature and thermocline depth to equal root-mean-square variability before computing joint empirical orthogonal functions. The amplitudes of the leading six functions give real coordinates. Both initial and final disturbances are measured in the Euclidean norm of these coordinates.

At a fixed phase, let $M\in\mathbb R^{6\times6}$ be the fitted linear map advancing a disturbance by three months. Composing successive partial maps around the **whole** cycle gives a return map whose eigenvalues estimate the Floquet multipliers. Take two real unit eigenvectors $u_1,u_2\in\mathbb R^6$ of this return map. The unstable direction $u_1$ has multiplier $\Lambda_1$ with $|\Lambda_1|>1$. The supplied vector $u_2$ is the fitted estimate of the neutral direction. Assume the vectors are linearly independent, not necessarily orthogonal, and put $U=[u_1\ u_2]$.

The greatest three-month amplification $a$ among initial disturbances in their span satisfies

$$
a^2=\max_{c\in\mathbb R^2,\ \|Uc\|_2=1}\|MUc\|_2^2
=\lambda_{\max}\!\left((U^{\mathsf T}U)^{-1}U^{\mathsf T}M^{\mathsf T}MU\right),
$$

where $\lambda_{\max}$ denotes the largest real eigenvalue. A corresponding eigenvector $c$ scaled so that $\|Uc\|_2=1$ gives an optimal initial disturbance $Uc$. The optimization is over this plane only.

## Depends on

- [Eigenvector of a linear map](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/has-eigenvector.md)
- [Eigenvalues of a linear map](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md)
- [Monodromy matrix and Floquet multipliers](../../../Analysis/ordinary-differential-equations/periodic-linear-systems-and-floquet-theory/monodromy-matrix-floquet-multipliers-and-floquet-exponents.md)

## Proof depends on

- [Reduced QR factorization](../../../LinearAlgebra/matrix-decompositions/qr-and-unitary-factorizations/qr-factorization/exists-qr.md)
- [Singular values from the adjoint square](../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-values/singular-values.md)
- [The spectral norm is the largest singular value](../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-value-decomposition/singular-value-decomposition-theorem/op-norm-eq-singular-values-zero.md)

## Remarks

The source's claims beyond the statement above. The authors fitted an unstable multiplier of about $-1.8$ and a second multiplier close to $+1$ (§2c, p. 3617; Fig. 2a, p. 3618). On their reconstructed cycle of about $4.3$ years, they found that during El Niño development the optimal gain was several times that of the unstable direction alone (§3b, Fig. 6a, pp. 3622–3623). They asked how much the phase of ENSO contributes to the spring forecast barrier, as distinct from the effect of the season itself (§4, p. 3624).

## Sources

- R. M. Samelson and E. Tziperman, [*Instability of the Chaotic ENSO: The Growth-Phase Predictability Barrier*](https://groups.seas.harvard.edu/climate/eli/reprints/Samelson-Tziperman-2001.pdf), *Journal of the Atmospheric Sciences* 58 (1 December 2001), §§2a–2c, pp. 3614–3617, field scaling on p. 3615 and Eqs. (1)–(6); §3a, p. 3620, and §3b, pp. 3621–3623, Eqs. (7)–(10).

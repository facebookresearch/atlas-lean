# Three-month optimal growth on the unstable and neutral ENSO modes

Samelson and Tziperman study disturbances along a Cane–Zebiak cycle with the background climate held at July. They use the leading six empirical orthogonal functions computed jointly for zonal wind, surface temperature and thermocline depth. The six amplitudes form the real coordinates of the state. They measure both initial and final disturbances in the Euclidean norm of these coordinates.

At a fixed phase, let $M\in\mathbb R^{6\times6}$ be the fitted linear map advancing a disturbance by three months. Let $u_1,u_2\in\mathbb R^6$ be the unit eigenvectors selected as unstable and neutral from the fitted return map for the **whole** cycle. This return map is the composition of successive partial maps around the cycle; its eigenvalues estimate the Floquet multipliers. Use linearly independent $u_1,u_2$, not necessarily orthogonal, and put $U=[u_1\ u_2]$.

The greatest three-month amplification $a$ among initial disturbances in their span satisfies

$$
a^2=\max_{c\in\mathbb R^2,\ \|Uc\|_2=1}\|MUc\|_2^2
=\lambda_{\max}\!\left((U^{\mathsf T}U)^{-1}U^{\mathsf T}M^{\mathsf T}MU\right),
$$

where $\lambda_{\max}$ denotes the largest real eigenvalue. A corresponding eigenvector $c$ scaled so that $\|Uc\|_2=1$ gives an optimal initial disturbance $Uc$. The optimization is over this plane only.

## Depends on

- [Eigenvector of a linear map](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/has-eigenvector.md)
- [Eigenvalues of a linear map](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md)

## Proof depends on

- [The spectral norm is the largest singular value](../../../LinearAlgebra/matrix-decompositions/singular-value-decomposition/singular-value-decomposition-theorem/op-norm-eq-singular-values-zero.md)

## Remarks

The source's claims beyond the statement above. On their reconstructed cycle of about $4.3$ years, the authors found that during El Niño development the optimal gain was several times that of the unstable direction alone (§3b, Fig. 6a, pp. 3622–3623). They asked how much the phase of ENSO contributes to the spring forecast barrier, as distinct from the effect of the season itself (§4, p. 3624).

## Sources

- R. M. Samelson and E. Tziperman, [*Instability of the Chaotic ENSO: The Growth-Phase Predictability Barrier*](https://groups.seas.harvard.edu/climate/eli/reprints/Samelson-Tziperman-2001.pdf), *Journal of the Atmospheric Sciences* 58 (1 December 2001), §§2a–2c, pp. 3614–3617, Eqs. (1)–(6); §3a, p. 3620, and §3b, pp. 3621–3623, Eqs. (7)–(10).

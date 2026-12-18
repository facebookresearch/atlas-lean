# Transfer entropy detects a direction that one-lag affine prediction misses

There is a
joint law of two binary pairs $(I_0,J_0)$ and $(I_1,J_1)$ with identical one-time marginal laws.
Use histories of length one, encode the bits by zero and one, and measure transfer entropy in bits.

1. $T_{J\to I}=1$ and $T_{I\to J}=0$.
2. $\operatorname{Cov}(I_u,J_v)=0$ for all $u,v\in\{0,1\}$.
3. Some affine predictor of $I_1$ from $I_0$ has mean squared error at most that of every affine
   predictor of $I_1$ from $(I_0,J_0)$. Thus adding $J_0$ does not reduce the minimum error.

The witness constructed here uses three independent fair bits $B_0,B_1,B_2$:
$(I_0,J_0)=(B_0,B_0\oplus B_1)$ and $(I_1,J_1)=(B_1,B_1\oplus B_2)$, where $\oplus$ is XOR.

## Sources

- T. Schreiber, *Measuring Information Transfer*, Phys. Rev. Lett. 85 (2000), 461–464; the text after Eq. (4) of arXiv:nlin/0001042v1 identifies the asymmetry.
- O. Stetter, D. Battaglia, J. Soriano and T. Geisel, PLoS Comput. Biol. 8 (2012), e1002653, Abstract and Fig. 6, compare transfer entropy with cross-correlation and Granger causality in simulations; the binary witness above is not taken from that study.

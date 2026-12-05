# Spacetime positive mass theorem via Witten's Dirac spinors

For a complete asymptotically flat spin initial data set $(M, g, k)$ obeying the dominant energy condition $\mu \ge |J|_g$, the ADM energy-momentum vector is future causal ($E \ge |P|$), and $E = 0$ forces an embedding in Minkowski space.

Let $(M, g, k)$ be a complete smooth asymptotically flat $n$-dimensional initial data set ($n \ge 3$) whose underlying manifold $M$ is spin (every orientable $3$-manifold is automatically spin). Define the matter energy density $\mu$ and momentum density $1$-form $J$ from the Einstein constraint operators by

$$
2\mu = R(g) + (\operatorname{tr}_g k)^2 - |k|_g^2, \qquad J = -\operatorname{div}_g k + d(\operatorname{tr}_g k).
$$

Assume $(\mu, J) \in L^1(M)$ and the **dominant energy condition** holds pointwise everywhere on $M$:

$$
\mu \ge |J|_g.
$$

**Theorem (Witten 1981; Parker–Taubes 1982; Beig–Chruściel 1996).** For every asymptotically flat end of the spin initial data set $(M, g, k)$ satisfying $\mu \ge |J|_g$:

1. **Future-causal ADM energy-momentum:** The ADM energy $E = m_{\mathrm{ADM}}(g)$ and ADM linear momentum $P = (P_1, \dots, P_n)$ satisfy

$$
E \ge |P| = \left( \sum_{i=1}^n P_i^2 \right)^{1/2} \ge 0.
$$

2. **Rigidity:** If $E = 0$ on some end, then $P = 0$, $\mu = 0$, $J = 0$, and $(M, g, k)$ isometrically embeds as a spacelike hypersurface with second fundamental form $k$ in $(n+1)$-dimensional flat Minkowski spacetime $\mathbb{R}^{1, n}$.

Witten's proof solves the elliptic hypersurface Dirac equation $\mathcal{D}\psi = 0$ for a Dirac spinor $\psi$ asymptotic to a constant spinor $\psi_0$ at infinity and integrates the Schrödinger–Lichnerowicz–Witten identity, expressing $E|\psi_0|^2 + \langle \psi_0, P \cdot \psi_0 \rangle$ as a manifestly nonnegative bulk integral.

## Depends on

- [Asymptotically flat manifolds and ADM mass](asymptotically-flat-initial-data-and-adm-mass.md)
- [Bartnik's coordinate invariance of the ADM mass](bartnik-coordinate-invariance-of-adm-mass.md)

## Proof depends on

- [Bartnik's coordinate invariance of the ADM mass](bartnik-coordinate-invariance-of-adm-mass.md)

## Sources

- E. Witten, "A new proof of the positive energy theorem", *Communications in Mathematical Physics* 80 (1981), 381–402. https://doi.org/10.1007/BF01208277, §§2–3 (spinor identity and proof of the positive energy theorem).
- T. Parker and C. H. Taubes, "On Witten's proof of the positive energy theorem", *Communications in Mathematical Physics* 84 (1982), 223–238. https://doi.org/10.1007/BF01208569, Theorem 1.1 (rigorous elliptic PDE existence and decay analysis of Witten's Dirac equation).
- R. Beig and P. T. Chruściel, "Killing vectors in asymptotically flat space-times. I. Asymptotically translational Killing vectors and the rigid positive energy theorem", *Journal of Mathematical Physics* 37 (1996), 1939–1961. https://doi.org/10.1063/1.531497, Theorem 1.3 (rigidity in the equality case $E = |P|$ and $E = 0$).
- D. A. Lee, *Geometric Relativity*, Graduate Studies in Mathematics 201, AMS, 2019. https://doi.org/10.1090/gsm/201, Chapter 5, §§5.1–5.3, Theorem 5.2 (complete exposition of Witten's proof and rigidity).

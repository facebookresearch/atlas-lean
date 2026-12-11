# Adjoint lattice and Janssen representation

For a full-rank phase-space lattice $\Lambda \subset \mathbb{R}^{2d}$, its adjoint lattice $\Lambda^\circ$ consists of all time-frequency shifts commuting with $\pi(\Lambda)$; Janssen's representation expands the Gabor frame operator $S_{g, \gamma, \Lambda}$ as an absolutely convergent series of shifts along $\Lambda^\circ$.

Let $d \ge 1$ and let $\Lambda = A \mathbb{Z}^{2d} \subset \mathbb{R}^{2d}$ ($A \in \mathrm{GL}_{2d}(\mathbb{R})$) be a full-rank lattice of covolume $|\Lambda| = |\det A| > 0$. Define the **adjoint lattice** $\Lambda^\circ \subset \mathbb{R}^{2d}$ by

$$
\Lambda^\circ = \bigl\{ \mu \in \mathbb{R}^{2d} : \pi(\mu)\pi(\lambda) = \pi(\lambda)\pi(\mu) \text{ for all } \lambda \in \Lambda \bigr\} = J (A^T)^{-1} \mathbb{Z}^{2d},
$$

where $J(x, \omega) = (\omega, -x)$ is the standard symplectic matrix. Then $|\Lambda^\circ| = |\Lambda|^{-1}$; for a separable lattice $\Lambda = \alpha \mathbb{Z}^d \times \beta \mathbb{Z}^d$ ($\alpha, \beta > 0$), $\Lambda^\circ = \beta^{-1} \mathbb{Z}^d \times \alpha^{-1} \mathbb{Z}^d$.

**Janssen representation.** If $g, \gamma \in S_0(\mathbb{R}^d)$ (more generally if the sequence $(\langle \gamma, \pi(\lambda^\circ) g \rangle)_{\lambda^\circ \in \Lambda^\circ}$ lies in $\ell^1(\Lambda^\circ)$ — Condition A'), then the mixed Gabor frame operator admits the representation

$$
S_{g, \gamma, \Lambda} = |\Lambda|^{-1} \sum_{\lambda^\circ \in \Lambda^\circ} \langle \gamma, \pi(\lambda^\circ) g \rangle\,\pi(\lambda^\circ),
$$

where the series converges absolutely in the operator norm on $\mathcal{B}(L^2(\mathbb{R}^d))$.

## Depends on

- [Gabor system and Gabor frame operator](gabor-system-and-frame-operator.md)
- [Heisenberg commutation relations and Fourier intertwining](../time-frequency-representations/heisenberg-commutation-relations.md)
- [Feichtinger algebra](../modulation-spaces-and-uncertainty/feichtinger-algebra.md)
- [Minimality and Poisson summation in Feichtinger's algebra](../modulation-spaces-and-uncertainty/feichtinger-algebra-minimality-and-poisson-summation.md)

## Proof depends on

- [Walnut representation of the Gabor frame operator](walnut-representation-of-gabor-frame-operator.md)
- [Minimality and Poisson summation in Feichtinger's algebra](../modulation-spaces-and-uncertainty/feichtinger-algebra-minimality-and-poisson-summation.md)
- [Heisenberg commutation relations and Fourier intertwining](../time-frequency-representations/heisenberg-commutation-relations.md)

## Sources

- A. J. E. M. Janssen, *Duality and biorthogonality for Weyl–Heisenberg frames*, J. Fourier Anal. Appl. 1 (1995), 403–436, §2–§3, [doi:10.1007/s00041-001-4017-4](https://doi.org/10.1007/s00041-001-4017-4).
- K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser Boston, 2001, Chapter 7, §7.2, Theorem 7.2.1, and Chapter 12, §12.1, [doi:10.1007/978-1-4612-0003-1](https://doi.org/10.1007/978-1-4612-0003-1).

# Chirp mass of a binary

The chirp mass $\mathcal{M} = (m_1 m_2)^{3/5}/(m_1 + m_2)^{1/5}$ is the combination of two masses that sets the leading-order frequency evolution of an inspiralling binary. It is symmetric, scales linearly with the masses, and never exceeds $4^{-3/5}$ times the total mass.

For masses $m_1, m_2 > 0$ let $M = m_1 + m_2$ be the total mass, $\mu = m_1 m_2 / M$ the reduced mass and $\eta = \mu / M = m_1 m_2 / M^2$ the symmetric mass ratio. The *chirp mass* is

$$
\mathcal{M} = \frac{(m_1 m_2)^{3/5}}{(m_1 + m_2)^{1/5}} = \mu^{3/5} M^{2/5} = \eta^{3/5} M .
$$

1. $\mathcal{M}$ is symmetric in $(m_1, m_2)$ and positively homogeneous of degree one: $\mathcal{M}(\lambda m_1, \lambda m_2) = \lambda\, \mathcal{M}(m_1, m_2)$ for $\lambda > 0$.
2. $0 < \eta \le \tfrac14$, with equality exactly when $m_1 = m_2$. Hence $\mathcal{M} \le 4^{-3/5} M \approx 0.435\, M$, with equality exactly for equal masses.
3. For fixed $\mathcal{M}$ and $\eta \in (0, \tfrac14]$ the masses, labelled so that $m_1 \ge m_2$, are recovered as $M = \eta^{-3/5}\mathcal{M}$ and $m_{1,2} = \tfrac12 M\big(1 \pm \sqrt{1 - 4\eta}\big)$; the chirp mass alone does not determine the pair.
4. $\mathcal{M}^{10/3} = \mu^2 M^{4/3}$, the combination that appears in the quadrupole luminosity of a circular binary.

For a source at cosmological redshift $z$, the masses inferred from the waveform are the *detector-frame* masses $(1+z)\, m_j$, and the detector-frame chirp mass is $(1+z)\mathcal{M}$, by part 1.

## Depends on

None.

## Proof depends on

None.

## Expansion

Part 1 is immediate from the formula. Part 2 is the arithmetic–geometric mean inequality $m_1 m_2 \le (m_1 + m_2)^2/4$. Part 3 solves $m_1 + m_2 = M$, $m_1 m_2 = \eta M^2$ as the roots of a quadratic, with $m_1 \ge m_2$ by convention. Part 4: $\mu^{2} M^{4/3} = (\mu^{3/5} M^{2/5})^{10/3}$. The chirp mass enters the [leading-order quadrupole chirp](leading-order-quadrupole-chirp.md) as the only mass parameter.

## Sources

- L. S. Finn and D. F. Chernoff, "Observing binary inspiral in gravitational radiation: One interferometer", *Physical Review D* 47 (1993), 2198–2219. [doi:10.1103/PhysRevD.47.2198](https://doi.org/10.1103/PhysRevD.47.2198)
- C. Cutler and É. É. Flanagan, "Gravitational waves from merging compact binaries: How accurately can one extract the binary's parameters from the inspiral waveform?", *Physical Review D* 49 (1994), 2658–2697. [doi:10.1103/PhysRevD.49.2658](https://doi.org/10.1103/PhysRevD.49.2658); [arXiv:gr-qc/9402014v1](https://arxiv.org/abs/gr-qc/9402014v1), §II.C, Eq. (16) (the chirp mass $\mu^{3/5} M^{2/5}$ as the mass parameter of the frequency evolution) and Eq. (19) (the waves reveal the redshifted chirp mass and reduced mass, $(1+z)$ times their true values), pp. 15–16.
- B. P. Abbott et al. (LIGO Scientific Collaboration and Virgo Collaboration), "Observation of Gravitational Waves from a Binary Black Hole Merger", *Physical Review Letters* 116 (2016), 061102 (the chirp-mass formula and the detector-frame convention). [doi:10.1103/PhysRevLett.116.061102](https://doi.org/10.1103/PhysRevLett.116.061102)

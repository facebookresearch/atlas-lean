# Helicity of a twistor

**Theorem.** For a twistor $Z = (\omega^A, \pi_{A'})$ with $\pi_{A'} \neq 0$, the momentum $p_a = \bar\pi_A \pi_{A'}$ and the angular momentum $M^{ab}$ built from $Z$ describe a massless particle. Its Pauli–Lubanski vector is $s\, p_a$, where the helicity is $s = \tfrac12 \Sigma(Z)$.

Notation is that of [twistor space and the incidence relation](twistor-space-and-incidence.md), units with $\hbar = 1$, and the normalizations of Penrose and Rindler (Volume 2, Chapter 6):

$$
M^{ab} = i\, \omega^{(A} \bar\pi^{B)} \varepsilon^{A'B'} - i\, \bar\omega^{(A'} \pi^{B')} \varepsilon^{AB}, \qquad S_a = \tfrac12\, e_{abcd}\, p^b M^{cd},
$$

where $e_{abcd}$ is the alternating tensor in its spinor form there. Then:

1. $p_a$ is a nonzero future-pointing null vector and $M^{ab}$ is real and antisymmetric;
2. $S_a = s\, p_a$ with $s = \tfrac12 Z^\alpha \bar Z_\alpha = \tfrac12 \Sigma(Z)$;
3. conversely, every pair $(p_a, M^{ab})$ with $p_a$ nonzero future null and Pauli–Lubanski vector proportional to $p_a$ arises from a twistor with $\pi \neq 0$, unique up to a phase $Z \mapsto e^{i\theta} Z$.

## Depends on

- [Twistor space and the incidence relation](twistor-space-and-incidence.md)

## Proof depends on

- [Twistor space and the incidence relation](twistor-space-and-incidence.md)

## Expansion

Part 2 is a direct spinor computation, carried out in Penrose and Rindler (Volume 2, Chapter 6) and in Penrose and MacCallum: expanding $e_{abcd}$ in $\varepsilon$-spinors and contracting with $p^b M^{cd}$ leaves $p_a$ times a multiple of $\omega^A \bar\pi_A + \bar\omega^{A'} \pi_{A'}$. Moving the origin to a point $y$ replaces $\omega^A$ by $\omega^A - i y^{AA'} \pi_{A'}$, which changes $M^{ab}$ as angular momentum should and leaves $s$ unchanged when $y$ is real. So $\mathbb{PN}$ is the space of helicity-zero (spinless) massless particles, matching the light rays of [real points and light rays](null-twistors-and-light-rays.md), and $\mathbb{PT}^{\pm}$ carries positive or negative helicity. Conventions with the opposite sign in the incidence relation reverse the sign of $s$.

## Sources

- R. Penrose and M. A. H. MacCallum, "Twistor theory: an approach to the quantisation of fields and space-time", Physics Reports 6 (1973), 241–316. https://doi.org/10.1016/0370-1573(73)90008-2
- R. Penrose and W. Rindler, *Spinors and Space-Time, Volume 2*, Cambridge University Press, 1986, Chapter 6. https://doi.org/10.1017/CBO9780511524486

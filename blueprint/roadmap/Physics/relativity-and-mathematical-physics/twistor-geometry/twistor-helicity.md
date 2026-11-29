# Helicity of a twistor

**Planned result.** A nonzero primed spinor determines a future null momentum, and the twistor bilinear defines a real antisymmetric angular momentum. Relating the Pauli–Lubanski vector to helicity and reconstructing the twistor require a matched convention and source.

Notation is that of [twistor space and the incidence relation](twistor-space-and-incidence.md), units with $\hbar = 1$, and the normalizations of Penrose and Rindler (Volume 2, Chapter 6):

$$
M^{ab} = i\, \omega^{(A} \bar\pi^{B)} \varepsilon^{A'B'} - i\, \bar\omega^{(A'} \pi^{B')} \varepsilon^{AB}, \qquad S_a = \tfrac12\, e_{abcd}\, p^b M^{cd},
$$

where $e_{abcd}$ is the alternating tensor in its spinor form there. Then:

1. $p_a$ is a nonzero future-pointing null vector and $M^{ab}$ is real and antisymmetric;
2. *(Deferred normalization check.)* Establish whether the displayed conventions give $S_a = s\, p_a$ with $s = \tfrac12 Z^\alpha \bar Z_\alpha = \tfrac12 \Sigma(Z)$;
3. *(Deferred converse.)* Determine whether every pair $(p_a, M^{ab})$ with $p_a$ nonzero future null, $M^{ab}$ real and antisymmetric, and Pauli–Lubanski vector proportional to $p_a$ arises in this way from a twistor with $\pi \neq 0$, unique up to a phase $Z \mapsto e^{i\theta} Z$.

## Depends on

- [Twistor space and the incidence relation](twistor-space-and-incidence.md)

## Proof depends on

- [Twistor space and the incidence relation](twistor-space-and-incidence.md)

## Expansion

Part 1 uses the factorization $p_{AA'}=\bar\pi_A\pi_{A'}$ and the conjugate pair of symmetric spinors in $M^{ab}$. For parts 2 and 3, source the orientation of $e_{abcd}$, the index-raising signs and the expression for $M^{ab}$ together. Contract with $p$ in those conventions, then fix a spin-frame partner to recover $\omega$ and track the residual phase. Bars and Picón give the helicity constraint; that constraint alone does not supply the bivector formula, its Pauli–Lubanski normalization or the converse. Treat these as acceptance checks until one readable source fixes the combined conventions and the domain of the converse.

## Sources

- R. Penrose and M. A. H. MacCallum, "Twistor theory: an approach to the quantisation of fields and space-time", Physics Reports 6 (1973), 241–316. https://doi.org/10.1016/0370-1573(73)90008-2
- R. Penrose and W. Rindler, *Spinors and Space-Time, Volume 2*, Cambridge University Press, 1986, Chapter 6. https://doi.org/10.1017/CBO9780511524486
- I. Bars and M. Picón, "Twistor transform in d dimensions and a unifying role for twistors", Physical Review D 73 (2006), 064033 (the helicity constraint). https://doi.org/10.1103/PhysRevD.73.064033

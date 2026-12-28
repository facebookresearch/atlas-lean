# The Module-SIS combination escapes a prescribed hyperplane

For any valid input $(B,S,H)$ to the Gaussian combining step for Module-SIS, use its stated width and oracle conditions. Assume also $\varepsilon(N)\le 1/100$, which holds for all large enough $N$ because $\varepsilon$ is negligible. Here $H$ is the prescribed hyperplane (an affine subspace of dimension $N-1$) in the ambient space of the module lattice with basis $B$, and $S$ is the input spanning set. Let $E$ denote the event that the oracle returns a valid solution on the sampled columns. For the output $h$ on success,

$$
\Pr[h\notin H\mid E]\ge\frac{1}{100}.
$$

The probability includes the Gaussian draws and the oracle's randomness.

## Expansion

Separate the hyperplane bound for a shifted discrete Gaussian (Lemma 2.7) from conditioning on the residues of the samples.

## Depends on

- [Gaussian combining step for Module-SIS](module-sis-combining-step.md)

## Proof depends on

- [Statistical distance of the Module-SIS challenge from uniform](module-sis-challenge-distance.md)

## Sources

- A. Langlois and D. Stehlé, [*Worst-Case to Average-Case Reductions for Module Lattices*](https://perso.ens-lyon.fr/damien.stehle/downloads/MSIS.pdf), authors’ PDF of 15 August 2013, §2.3, Lemma 2.7, p. 9 and §3.2, paragraph after Lemma 3.9 and Lemma 3.10, pp. 13–14. Published in [*Designs, Codes and Cryptography* 75(3), 565–599 (2015)](https://doi.org/10.1007/s10623-014-9938-4).

# Membership and length of the Module-SIS combination

Consider the Gaussian combining step for Module-SIS with all its input, width and oracle conditions. Write $M$ for its module lattice of dimension $N$, $S$ for the input spanning set and $\|S\|$ for the maximum Euclidean length in $S$. Condition on the oracle returning a valid solution $z$ on the sampled columns.

The combination $h=q^{-1}\sum_{i=1}^m z_i y_i$ of the $m$ Gaussian samples $y_i$ at modulus $q$ belongs to $M$. Its length satisfies

$$
\|h\|\le \frac{\|S\|}{2}
$$

except with probability negligible in $N$, meaning smaller than every inverse polynomial for sufficiently large $N$.

## Expansion

Separate the tail estimate for a nonzero module combination of independent shifted Gaussian samples used in the proof of Lemma 3.11.

## Depends on

- [Gaussian combining step for Module-SIS](module-sis-combining-step.md)
- [Negligible advantage](../../../security-games/asymptotic-security/negligible-adv.md)

## Proof depends on

- [Statistical distance of the Module-SIS challenge from uniform](module-sis-challenge-distance.md)

## Sources

- A. Langlois and D. Stehlé, [*Worst-Case to Average-Case Reductions for Module Lattices*](https://perso.ens-lyon.fr/damien.stehle/downloads/MSIS.pdf), authors’ PDF of 15 August 2013, §2.4, Lemma 2.11, pp. 10–11 and §3.2, Lemma 3.11 and its proof, p. 14. Published in [*Designs, Codes and Cryptography* 75(3), 565–599 (2015)](https://doi.org/10.1007/s10623-014-9938-4).

# Statistical distance of the Module-SIS challenge from uniform

Use the Gaussian combining step for Module-SIS with all its input and width conditions. Let $P$ be the joint law of its $m$ columns $a_i=\Theta^{-1}(y_i\bmod qM)$ **before** the oracle call. Let $U$ be uniform on $X=((R/qR)^d)^m$, where $R$ is the integer ring, $d$ the module rank and $q$ the modulus. With $\varepsilon$ the smoothing error of the incremental input, the statistical distance satisfies

$$
\frac12\sum_{a\in X}|P(a)-U(a)|\le 2m\varepsilon.
$$

## Expansion

Separate the discrete Gaussian bound modulo a full-rank sublattice (Lemma 2.6) from the product bound for the columns.

## Depends on

- [Gaussian combining step for Module-SIS](module-sis-combining-step.md)
- [Total variation distance between finite measures](../../../../../Probability/convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md)

## Proof depends on

- [Statistical distance of products and with shared public samples](../../../../../Probability/foundations/statistical-distance-and-couplings/statistical-distance-products-and-shared-samples.md)
- [Smoothing parameter of a lattice](../../lattice-and-code-based-cryptography/lattice-gaussians-and-smoothing-parameter/smoothing-parameter.md)

## Sources

- A. Langlois and D. Stehlé, [*Worst-Case to Average-Case Reductions for Module Lattices*](https://perso.ens-lyon.fr/damien.stehle/downloads/MSIS.pdf), authors’ PDF of 15 August 2013, §2, p. 5, §2.3, Lemma 2.6, p. 9 and §3.2, Lemma 3.9 and its proof, p. 13. Published in [*Designs, Codes and Cryptography* 75(3), 565–599 (2015)](https://doi.org/10.1007/s10623-014-9938-4).

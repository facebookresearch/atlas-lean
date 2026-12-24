# Module-SIS with the canonical Euclidean norm

Take a cyclotomic field $K$ with ring of integers $R$, positive integers $d,m,q$ and a real bound $\beta>0$. Put $R_q=R/qR$. An instance of $\mathrm{M\text{-}SIS}_{q,m,\beta}$ consists of $m$ independent uniform columns $a_i\in R_q^d$. A valid answer is a vector $z\in R^m$ satisfying

$$
\sum_{i=1}^m (z_i\bmod qR)\,a_i=0\quad\text{in }R_q^d,
\qquad 0<\left(\sum_{i=1}^m\sum_{\sigma:K\to\mathbb C}
|\sigma(z_i)|^2\right)^{1/2}\le\beta.
$$

The sum runs over all field embeddings. The size constraint is on the whole embedded vector, not on each polynomial coefficient.

## Depends on

- [Cyclotomic module lattices in the canonical embedding](cyclotomic-module-lattice.md)

## Sources

- A. Langlois and D. Stehlé, [*Worst-Case to Average-Case Reductions for Module Lattices*](https://perso.ens-lyon.fr/damien.stehle/downloads/MSIS.pdf), authors’ PDF of 15 August 2013, §2.2, p. 8 and §3.1, Definition 3.5, p. 12. Published in [*Designs, Codes and Cryptography* 75(3), 565–599 (2015)](https://doi.org/10.1007/s10623-014-9938-4).

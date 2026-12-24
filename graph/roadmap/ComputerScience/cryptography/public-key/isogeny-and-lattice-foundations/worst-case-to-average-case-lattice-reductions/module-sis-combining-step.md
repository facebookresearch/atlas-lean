# Gaussian combining step for Module-SIS

Let $(B,S,H)$ be a modular incremental independent vectors input with parameters $\gamma\ge1$ and $\varepsilon=N^{-\omega(1)}>0$. Here $B$ is a lattice basis of a rank-$d$ module $M$ over the integer ring $R$ of a cyclotomic field $K$ of degree $n$, $N=nd$, $H$ is a hyperplane (an affine subspace of dimension $N-1$) and $\|S\|$ is the maximum Euclidean length in the spanning set $S$.

Take positive integers $m,q$ and a real $\beta>0$, depending on $N$, with $m$ and $\log q$ polynomially bounded. Let $\gamma\ge\beta\sqrt N\,\omega(\sqrt{\log N})$ and $q\ge\beta\sqrt N\,\omega(\log N)$. Here $\omega(f)$ denotes a factor whose ratio to $f$ tends to infinity as $N\to\infty$. Use a positive $t=\omega(\sqrt{\log N})$ and a width $s$ satisfying

$$
\max\{2q/\gamma,\sqrt{\log N}\}\,\|S\|
\le s\le \frac{q\|S\|}{2\beta t\sqrt N}.
$$

Write $R_q=R/qR$. Use the module isomorphism $\Theta:R_q^d\to M/qM$ from a pseudo-basis $M=\sum_{j=1}^d I_j b_j$: choose $u_j\in I_j$ with $u_jR+qI_j=I_j$ and send a tuple of residue classes with representatives $x_j\in R$ to the class of $\sum_j u_j x_j b_j$.

Draw $y_1,\ldots,y_m$ independently from the discrete Gaussian $D_{M,s,0}$ on $M$ of width $s$ and centre zero. Give only the columns

$$
a_i=\Theta^{-1}(y_i\bmod qM)\qquad(1\le i\le m)
$$

to a polynomial-time Module-SIS oracle with inverse-polynomial or better success probability on uniform inputs. When it returns a valid solution $z\in R^m$ for bound $\beta$, the output of the step is

$$
h=\frac{1}{q}\sum_{i=1}^m z_i y_i.
$$

## Depends on

- [Incremental independent vectors at the smoothing parameter](incremental-independent-vectors.md)
- [Module-SIS with the canonical Euclidean norm](canonical-norm-module-sis.md)
- [Gaussian function, Gaussian mass and discrete Gaussian on a lattice](../../lattice-and-code-based-cryptography/lattice-gaussians-and-smoothing-parameter/discrete-gaussian-on-a-lattice.md)
- [Probabilistic polynomial-time Turing machines](../../../security-games/asymptotic-security/probabilistic-polynomial-time-turing-machines.md)
- [Negligible advantage](../../../security-games/asymptotic-security/negligible-adv.md)

## Sources

- A. Langlois and D. Stehlé, [*Worst-Case to Average-Case Reductions for Module Lattices*](https://perso.ens-lyon.fr/damien.stehle/downloads/MSIS.pdf), authors’ PDF of 15 August 2013, §2, p. 5, §2.1, p. 7 (quotient isomorphism), §3.1, Theorem 3.6, p. 12 and §3.2, algorithm before Lemma 3.9, p. 13. Published in [*Designs, Codes and Cryptography* 75(3), 565–599 (2015)](https://doi.org/10.1007/s10623-014-9938-4).

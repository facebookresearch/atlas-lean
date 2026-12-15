# Regular singular two-dimensional systems can have arbitrarily high coefficient poles

For each integer $m\ge1$, set

$$A_m(z)=\frac1z\begin{pmatrix}0&z^{-m}\\ z^m&m\end{pmatrix},\qquad U_m(z)=\begin{pmatrix}1&0\\0&z^m\end{pmatrix},\qquad M=\begin{pmatrix}0&1\\1&0\end{pmatrix}.$$

The system $w'=A_m(z)w$ has a regular singularity at zero: on a slit punctured disc a fundamental matrix is $U_m(z)\exp(M\log z)$ with $U_m$ holomorphic across zero. Yet the upper-right coefficient is $z^{-m-1}$. The largest pole order among the entries of $A_m$ is therefore $m+1$, with no bound independent of $m$. Regularity does not force a simple pole in the given coordinates.

## Depends on

- [A regular singular point permits at most poles in the coefficient matrix](regular-singular-systems-have-meromorphic-coefficients.md)
- [Simple singularity of a complex linear system](../../../differential-equations-in-the-complex-domain/simple-singularity-of-a-linear-system.md)
- [Power of a complex variable with a matrix exponent](../../../differential-equations-in-the-complex-domain/power-of-a-complex-variable-with-matrix-exponent.md)
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../../special-functions/elementary-transcendental-functions/principal-logarithm-holomorphic.md): the logarithm fixes the meaning of the matrix power on the slit disc.
- [Multiplicity of a pole](../../../entire-functions/tur-n-s-three-value-problem/pole-mult.md): the order here is the order of an entry of the displayed matrix, not an order assigned to its solutions.

## Proof depends on

- [A regular singular point permits at most poles in the coefficient matrix](regular-singular-systems-have-meromorphic-coefficients.md): use the factorization identity from the proof: $U_m' U_m^{-1}$ has diagonal entries $0,m/z$ and $z^{-1}U_m M U_m^{-1}$ has off-diagonal entries $z^{-m-1},z^{m-1}$ in that order. Their sum is $A_m$.
- [Determinant of the matrix exponential](../../../../../LinearAlgebra/determinants-and-matrix-identities/matrix-exponential/matrix-det-exp-eq-exp-trace.md): $\det U_m=z^m$ is nonzero on the punctured disc, and the exponential is invertible there, so the two columns do form a fundamental matrix.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=144), author-hosted preliminary version, AMS Graduate Studies in Mathematics 140, §4.3, [example (4.95), p. 134](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=145), immediately after Lemma 4.10. The surrounding text explicitly states that pole order is unrestricted.

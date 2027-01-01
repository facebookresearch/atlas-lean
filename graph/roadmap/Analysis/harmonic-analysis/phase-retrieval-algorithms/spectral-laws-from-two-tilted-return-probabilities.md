# Spectral laws from two tilted return probabilities

Let $A$ be self-adjoint and let $v$ be a unit vector whose scalar energy law $\mu$ has compact support on the real line. Fix a known $h>0$. For $a=0,h$ use the normalized state $v_a=e^{aA/2}v/\|e^{aA/2}v\|$ and observe the exact real function

$$R_a(t)=|\langle v_a,e^{-itA}v_a\rangle|^2.$$

Neither the phases of the amplitudes nor the normalization of the tilted state are supplied. The two probabilities determine $\mu$ up to **translation in energy**, and every translate gives the same records. This concerns the state law, not the spectrum invisible to the state. A known negative tilt works by interchanging the two records, using the positive reverse tilt and then undoing it. Exact observations on any nonempty open time interval for each record suffice; the intervals need not agree.

## Depends on

- [Scalar spectral measure of a vector](../../operator-theory/spectral-theory/spectral-theorem-for-bounded-self-adjoint-operat/exists-spectral-measure.md): the energy law $\mu$ of $v$, and the laws of the tilted states.

## Proof depends on

- [Inversion formula for characteristic functions](../../../Probability/characteristic-functions/characteristic-functions-of-finite-measures/inversion-formula/levy-inversion-formula.md): a probability law on the line is determined by its characteristic function.

## Expansion

A good expansion links pages for:

- The energy law of the tilted state: $d\mu_a(E)=e^{aE-K(a)}\,d\mu(E)$ with $K(x)=\log\int e^{xE}\,d\mu(E)$.
- The return probability $R_a$ as the characteristic function of the gap law $E-E'$ of two independent energies drawn from $\mu_a$.
- Identity theorem for the entire Fourier–Laplace transform of a compactly supported law (data on an open interval suffice).
- Telescoping recovery of $b-K'(x)$, with $b=\max\operatorname{supp}\mu$, from the two gap laws, and the limit $K'(z)\to b$ as $z\to+\infty$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=116), AMS Graduate Studies in Mathematics 157 (2014), §3.1, Theorem 3.2, (3.29)–(3.30), printed p. 104, for the spectral integral and vector-state identities; §5.1, Theorem 5.1(i), printed pp. 145–146, for the unitary evolution. The main result is derived here.

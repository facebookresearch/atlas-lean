# Draper quantum Fourier-transform phase adder

Conjugating a single-qubit diagonal phase layer $\Phi(c)$ (or controlled-phase rotations from $|a\rangle$) by the $n$-qubit quantum Fourier transform computes in-place addition $|b\rangle \mapsto |(b + c) \bmod 2^n\rangle$ with zero carry ancillas using $O(n^2)$ exact gates or $O(n \log(n/\varepsilon))$ approximate-QFT gates.

Let $n \ge 1$ be an integer, let $\mathrm{QFT}_{2^n}$ denote the $n$-qubit quantum Fourier transform mapping $|b\rangle \mapsto 2^{-n/2} \sum_{y=0}^{2^n - 1} e^{2\pi i b y / 2^n} |y\rangle$ (with little-endian bit representation $b = \sum_{j=0}^{n-1} b_j 2^j$), and let $R_k = \operatorname{diag}(1, e^{2\pi i / 2^k})$ ($1 \le k \le n$) be the single-qubit dyadic phase rotation.

**(Theorem, Draper QFT Adder; Beauregard 2003, Section 2.1; Barenco et al. 1996).**

**(1) Exact Fourier-basis constant and quantum-register addition.** For any classical constant $c \in \{0, \dots, 2^n - 1\}$, define the single-qubit diagonal layer $\Phi(c) = \bigotimes_{j=0}^{n-1} P_j(c)$, where output qubit $j$ (carrying bit $y_j$ of $y = \sum_{j=0}^{n-1} y_j 2^j$, or equivalently bit $n - 1 - j$ in standard bit-reversed QFT circuit output order) receives the phase gate $\operatorname{diag}(1, \exp(2\pi i c / 2^{n - j}))$ (a product of at most $n - j$ dyadic gates $R_k$). Then for every computational basis state $|b\rangle$,

$$
\mathrm{QFT}_{2^n}^\dagger\, \Phi(c)\, \mathrm{QFT}_{2^n} |b\rangle = |(b + c) \bmod 2^n\rangle,
$$

using $0$ carry ancillas and $n$ single-qubit phase rotations inside the Fourier basis (or $n(n + 1)/2 = O(n^2)$ controlled-$R_k$ gates for quantum-register addition $|a\rangle |b\rangle \mapsto |a\rangle |(a + b) \bmod 2^n\rangle$).

**(2) Banded approximate QFT variant.** Truncating all controlled-phase rotations $R_k$ with $k > m = \lceil \log_2(n/\varepsilon) \rceil + O(1)$ approximates the QFT and Fourier adder to operator-norm error $\varepsilon > 0$ using $O(n \log(n/\varepsilon))$ controlled-phase gates (Barenco et al. 1996, Section III; Beauregard 2003, Section 2.1).

## Proof sketch

In the tensor-product factorization of the QFT, $\mathrm{QFT}_{2^n}|b\rangle = \bigotimes_{j=0}^{n-1} \frac{1}{\sqrt{2}}\bigl(|0\rangle + e^{2\pi i b / 2^{n - j}}|1\rangle\bigr)$. Applying $P_j(c) = \operatorname{diag}(1, e^{2\pi i c / 2^{n - j}})$ to the $j$-th factor multiplies the $|1\rangle$ amplitude by $e^{2\pi i c / 2^{n - j}}$, producing $\bigotimes_{j=0}^{n-1} \frac{1}{\sqrt{2}}\bigl(|0\rangle + e^{2\pi i (b + c) / 2^{n - j}}|1\rangle\bigr) = \mathrm{QFT}_{2^n}|(b + c) \bmod 2^n\rangle$ because $e^{2\pi i \cdot 2^n / 2^{n - j}} = e^{2\pi i \cdot 2^j} = 1$. Applying $\mathrm{QFT}_{2^n}^\dagger$ recovers $|(b + c) \bmod 2^n\rangle$. Dropping rotations $R_k$ with $k > m$ incurs at most $2\pi / 2^k$ operator-norm error per gate; summing over $n$ qubits and $k > m$ bounds the total error by $O(n \cdot 2^{-m}) \le \varepsilon$.

## Depends on

- [Quantum Fourier transform matrix](../quantum-fourier-transform/qft-matrix.md)
- [Gates of the exact quantum Fourier transform circuit](../quantum-fourier-transform/qftgate.md)

## Proof depends on

- [Quantum Fourier transform matrix](../quantum-fourier-transform/qft-matrix.md)
- [Gates of the exact quantum Fourier transform circuit](../quantum-fourier-transform/qftgate.md)

## Sources

- S. Beauregard, *Circuit for Shor's algorithm using $2n+3$ qubits*, Quantum Inf. Comput. 3 (2003), 175–185, Section 2.1. [https://doi.org/10.26421/QIC3.2-8](https://doi.org/10.26421/QIC3.2-8)
- A. Barenco, A. Ekert, K.-A. Suominen and P. Törmä, *Approximate quantum Fourier transform and decoherence*, Phys. Rev. A 54 (1996), 139–146, Section III. [https://doi.org/10.1103/PhysRevA.54.139](https://doi.org/10.1103/PhysRevA.54.139)

# First-register peak probability for modular order finding

Let $a,N$ be integers with $1<a<N$ and $\gcd(a,N)=1$. Write $r$ for the multiplicative
order of $a$ modulo $N$. Consider modular order finding with $m=\lfloor\log_2(2N^2)\rfloor$ control qubits and
$q=2^m$. Take the two-register state before the Fourier transform to be

$$
\frac{1}{\sqrt q}\sum_{t=0}^{q-1}|t\rangle |a^t\bmod N\rangle .
$$

Apply the inverse Fourier transform $A_q^*$ to the first register and measure that register
in the computational basis, obtaining an integer $c$ with $0\le c<q$.
For each integer $0\le k<r$, let $c_k=\lfloor qk/r+1/2\rfloor$ be the nearest integer
to $qk/r$. Then

$$
\Pr[c=c_k]\ \ge\ \frac{4}{\pi^2 r}.
$$

This is a marginal probability: no particular second-register value is required.

## Depends on

- [Order of an element of a group](../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md)
- [Shor's state before the Fourier transform](../shor-s-order-finding-algorithm/period-state.md)
- [Quantum Fourier transform matrix](../../../QuantumInformation/quantum-operations/quantum-fourier-transform/qft-matrix.md)
- [Positive-operator-valued measurements and the Born rule](../../../QuantumInformation/quantum-operations/povms-and-measurement-readout/povm-and-born-rule.md)

## Proof depends on

- [The quantum Fourier transform is unitary](../../../QuantumInformation/quantum-operations/quantum-fourier-transform/qft-matrix-mem-unitary-group.md), for the expansion of $|1\rangle$ in the Fourier basis of the orbit $1,a,\ldots,a^{r-1}$ modulo $N$.
- [Coefficient bound](../phase-estimation-coefficient-bound/four-div-pi-sq-le-norm-sq-pe-amp.md)

## Sources

- Y. Peng, K. Hietala, R. Tao, L. Li, R. Rand, M. Hicks and X. Wu, *A formally certified end-to-end
  implementation of Shor's factorization algorithm*, Proc. Natl. Acad. Sci. USA 120 (2023), e2218775120,
  <https://doi.org/10.1073/pnas.2218775120>, read in its open-access Europe PMC copy (PMC10214188): section
  "Overview of Our Implementation" (expansion of $|1\rangle$ in eigenstates and the bound $4/(\pi^2 r)$), and
  SI Appendix §1.E, p. 4 (phase estimation with the inverse transform), §2.A, p. 5 (register sizes, input state
  and measurement), §2.D, p. 7 (controlled modular powers) and §3.A, p. 8 (order-finding hypotheses and the
  nearest-integer bound).
- Preprint of the same work: [arXiv:2204.07112v1](https://arxiv.org/pdf/2204.07112v1), Appendices A.2 and B.1,
  p. 12, B.4, p. 14 and C.1, p. 15.

# Beauregard $2n + 3$-qubit QFT modular exponentiation circuit for Shor's algorithm

Combining Draper's QFT constant-adder modulo $N$, in-place modular multiplication via forward multiply-add and inverse uncomputation, and the Griffiths–Niu single-qubit semiclassical QFT compiles $n$-bit Shor order finding onto exactly $2n + 3$ qubits with $O(n^3 \log(n/\varepsilon))$ gates.

Let $N \ge 3$ be an odd $n$-bit composite integer ($2^{n-1} \le N < 2^n$) and let $a \in (\mathbb{Z}/N\mathbb{Z})^\times$ be coprime to $N$.

**(Theorem, Beauregard 2003, Sections 2–3).** Shor's order-finding circuit for $(a, N)$ with precision $2n$ phase bits can be compiled onto exactly

$$
2n + 3 \text{ logical qubits}
$$

allocated as: an $n$-qubit state register $|x\rangle$, an $(n + 1)$-qubit accumulator register $|b\rangle$ (with one overflow sign bit), $1$ clean modular-reduction ancilla qubit, and $1$ recycled semiclassical QFT control qubit.

**(1) Doubly controlled QFT modular addition.** Using Draper's Fourier-basis constant adder $\Phi(c)$ on the $(n + 1)$-qubit register $|b\rangle$ ($0 \le b < N$, $0 \le c < N$), the doubly controlled modular adder implements

$$
|c_1, c_2\rangle |b\rangle |0\rangle \longmapsto |c_1, c_2\rangle \bigl|(b + c_1 c_2\, c) \bmod N\bigr\rangle |0\rangle
$$

by adding $c$ conditioned on $c_1 c_2 = 1$, subtracting $N$, copying the overflow sign bit to the clean ancilla, conditionally adding back $N$, and restoring the ancilla via inverse addition and comparison against $c$, using $O(n^2)$ exact (or $O(n \log(n/\varepsilon))$ approximate, to operator-norm error $\varepsilon > 0$) elementary gates.

**(2) Controlled in-place modular multiplication and total Shor cost.** Applying $n$ doubly controlled modular additions of $2^i c \bmod N$ computes $|c_1\rangle |x\rangle |0\rangle \mapsto |c_1\rangle |x\rangle |(c_1 c x) \bmod N\rangle$ (for $0 \le x < N$); swapping the two $n$-qubit registers conditioned on $c_1 = 1$ and uncomputing with $c^{-1} \bmod N$ yields in-place controlled multiplication

$$
|c_1\rangle |x\rangle |0\rangle \longmapsto |c_1\rangle \bigl|c^{c_1} x \bmod N\bigr\rangle |0\rangle
$$

in $O(n^3)$ exact (or $O(n^2 \log(n/\varepsilon))$ approximate) gates. Iterating this controlled multiplier for $c = a^{2^k} \bmod N$ ($k = 2n - 1, \dots, 0$) under the single-qubit semiclassical QFT executes Shor's order-finding algorithm on $2n + 3$ qubits in $O(n^4)$ exact gates (or $O(n^3 \log(n/\varepsilon))$ approximate gates at depth $O(n^3)$).

## Proof sketch

Because $0 \le b < N$ and $0 \le c < N$, we have $0 \le b + c < 2N < 2^{n+1}$, so one extra sign bit in $|b\rangle$ suffices to detect $b + c \ge N$ without wraparound modulo $2^{n+1}$ when subtracting $N$. When $c_1 c_2 = 0$, the controlled $+c$ is skipped, so subtracting $N$ always sets the sign bit (since $b < N$), triggering the conditional $+N$ restoration and returning $|b\rangle$ with ancilla restored to $|0\rangle$. When $c_1 c_2 = 1$, $(b + c) \bmod N < c$ holds iff $b + c \ge N$, cleanly uncomputing the ancilla. Similarly, when $c_1 = 0$, the controlled additions, controlled swap, and controlled inverse additions all act as the identity, preserving $|x\rangle |0\rangle$; when $c_1 = 1$, the forward step yields $|x\rangle |cx \bmod N\rangle$, the swap gives $|cx \bmod N\rangle |x\rangle$, and subtracting $c^{-1}(cx) \bmod N = x$ restores $|0\rangle$. Total qubits: $n + (n + 1) + 1 + 1 = 2n + 3$.

## Depends on

- [Draper quantum Fourier-transform phase adder](draper-qft-phase-adder.md)
- [Griffiths–Niu semiclassical single-qubit iterative quantum Fourier transform](semiclassical-single-qubit-iterative-qft.md)
- [Reversible modular multiplication by a constant unit](../../../ComputerScience/quantum-algorithms/reversible-modular-multiplication-by-a-constant-unit.md)

## Proof depends on

- [Draper quantum Fourier-transform phase adder](draper-qft-phase-adder.md)
- [Griffiths–Niu semiclassical single-qubit iterative quantum Fourier transform](semiclassical-single-qubit-iterative-qft.md)
- [Reversible modular multiplication by a constant unit](../../../ComputerScience/quantum-algorithms/reversible-modular-multiplication-by-a-constant-unit.md)

## Sources

- S. Beauregard, *Circuit for Shor's algorithm using $2n+3$ qubits*, Quantum Inf. Comput. 3 (2003), 175–185, Sections 2–3. [https://doi.org/10.26421/QIC3.2-8](https://doi.org/10.26421/QIC3.2-8)

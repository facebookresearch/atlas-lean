# Gidney $4n - 4$ $T$-gate ripple-carry quantum adder

Replacing each carry compute–uncompute Toffoli pair with Gidney's temporary logical-AND gadget implements reversible in-place $n$-bit addition modulo $2^n$ ($n \ge 2$) on $3n - 1$ qubits ($n - 1$ clean ancillas) using exactly $4n - 4$ $T$-gates ($4n$ $T$-gates with carry-out), halving the $8n - 8$ $T$-count of Cuccaro's adder with $4$-$T$ Toffolis.

Let $n \ge 2$ be an integer and let $|a\rangle, |b\rangle$ be $n$-qubit registers.

**(Theorem, Gidney 2018, Section 3).** Over Clifford+$T$ with intermediate Pauli measurements and classically controlled Clifford corrections:

**(1) Exact $4n - 4$ $T$-count modulo $2^n$.** There is an in-place carry-ripple circuit computing $|a\rangle |b\rangle |0\rangle^{\otimes (n-1)} \mapsto |a\rangle |(a + b) \bmod 2^n\rangle |0\rangle^{\otimes (n-1)}$ using

$$
n - 1 \text{ temporary logical-AND pairs}, \qquad 4n - 4 \text{ } T\text{-gates}, \qquad n - 1 \text{ clean ancilla qubits},
$$

and $T$-depth $2n - 2$ (halving the $8n - 8$ $T$-gate count of the $2n - 2$ Toffoli modulo-$2^n$ Cuccaro adder compiled with $4$-$T$ Toffoli gadgets).

**(2) Carry-out and controlled addition variants.** Including a carry-out target qubit $|z\rangle$ adds one temporary logical-AND stage for $c_n$, giving $4n$ $T$-gates and $n$ clean ancillas; adding a single external control qubit $|q\rangle$ computes $|q\rangle |a\rangle |b\rangle \mapsto |q\rangle |a\rangle |(b + q a) \bmod 2^n\rangle$ using $8n + O(1)$ $T$-gates (Gidney 2018, Section 3).

## Proof sketch

Write the carry recurrence as $c_{i+1} = c_i \oplus \bigl((a_i \oplus c_i) \wedge (b_i \oplus c_i)\bigr)$ for $0 \le i \le n - 2$ (with $c_0 = 0$, so $c_1 = a_0 \wedge b_0$). For each $i = 0, \dots, n - 2$, compute $a_i \oplus c_i$ and $b_i \oplus c_i$ with two CNOTs, compute their logical AND into a fresh clean ancilla $t_{i+1}$ using $4$ $T$-gates, and XOR $c_i$ into $t_{i+1}$ so that $t_{i+1} = c_{i+1}$. Once $c_1, \dots, c_{n-1}$ are stored in the $n - 1$ ancillas, XOR $a_{n-1} \oplus c_{n-1}$ into $b_{n-1}$ for the top sum bit, then sweep backward from $i = n - 2$ down to $0$: undo the XOR of $c_i$ on $t_{i+1}$, uncompute $(a_i \oplus c_i) \wedge (b_i \oplus c_i)$ from $t_{i+1}$ via zero-$T$ $X$-basis measurement and classically controlled $\mathrm{CZ}$, restore $a_i$, and leave $a_i \oplus b_i \oplus c_i = s_i$ in $b_i$. The total $T$-count is $4(n - 1) = 4n - 4$.

## Depends on

- [Gidney temporary logical-AND gadget and zero-$T$ measurement uncomputation](gidney-temporary-logical-and-and-zero-t-uncomputation.md)
- [Cuccaro one-ancilla ripple-carry quantum adder](cuccaro-one-ancilla-ripple-carry-quantum-adder.md)

## Proof depends on

- [Gidney temporary logical-AND gadget and zero-$T$ measurement uncomputation](gidney-temporary-logical-and-and-zero-t-uncomputation.md)
- [In-place ripple-carry addition and MAJ/UMA reversible gates](in-place-ripple-carry-addition-and-maj-uma-gates.md)

## Sources

- C. Gidney, *Halving the cost of quantum addition*, Quantum 2 (2018), 74, Section 3. [https://doi.org/10.22331/q-2018-06-18-74](https://doi.org/10.22331/q-2018-06-18-74)

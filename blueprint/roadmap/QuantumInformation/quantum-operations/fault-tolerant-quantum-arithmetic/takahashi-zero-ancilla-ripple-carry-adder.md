# Takahashi–Tani–Kunihiro zero-ancilla ripple-carry quantum adder

For every $n \ge 2$, the Takahashi–Tani–Kunihiro circuit implements reversible in-place $n$-bit addition with carry-out on $2n + 1$ qubits (zero ancillas) using $2n - 1$ Toffoli gates, and $n$-bit addition modulo $2^n$ on $2n$ qubits (zero ancillas) using $2n - 3$ Toffoli gates.

Let $n \ge 2$ be an integer and let registers $|a\rangle, |b\rangle$ each hold $n$ qubits ($a, b \in \{0, \dots, 2^n - 1\}$).

**(Theorem, Takahashi–Tani–Kunihiro 2010, Section 3).** Over the gate set $\{\mathrm{CNOT}, \mathrm{CCX}\}$ with zero ancilla qubits:

**(1) Zero-ancilla addition with carry-out.** On $2n + 1$ qubits $|a\rangle |b\rangle |z\rangle$, there is an explicit ripple-carry circuit mapping $|a\rangle |b\rangle |z\rangle \mapsto |a\rangle |(a + b) \bmod 2^n\rangle |z \oplus c_n\rangle$ (where $c_n = \lfloor (a + b) / 2^n \rfloor$) using

$$
2n - 1 \text{ Toffoli gates}, \qquad 5n - 5 \text{ CNOT gates}, \qquad 0 \text{ ancilla qubits},
$$

and circuit depth $O(n)$ (with $5n - 5 \le 5n - 3$ CNOTs; Takahashi–Tani–Kunihiro 2010, Section 3).

**(2) Zero-ancilla addition modulo $2^n$.** Omitting the carry-out qubit $z$ and writing the top carry $c_{n-1}$ directly into $b_{n-1}$ yields an in-place circuit on the exact minimum $2n$ qubits mapping $|a\rangle |b\rangle \mapsto |a\rangle |(a + b) \bmod 2^n\rangle$ using $2n - 3$ Toffoli gates (for every $n \ge 2$) and $0$ ancilla qubits.

## Proof sketch

For (1), execute six stages on $(a_0, \dots, a_{n-1}, b_0, \dots, b_{n-1}, z)$: (i) $\mathrm{CNOT}_{a_i \to b_i}$ for $i = 1, \dots, n - 1$ ($n - 1$ CNOTs), storing $p_i = a_i \oplus b_i$ in $b_i$; (ii) $\mathrm{CNOT}_{a_{n-1} \to z}$ followed by the reverse cascade $\mathrm{CNOT}_{a_i \to a_{i+1}}$ for $i = n - 2$ down to $1$ ($n - 1$ CNOTs, storing $a_i \oplus a_{i-1}$ on $a_i$ for $i \ge 2$ and $z \oplus a_{n-1}$ on $z$); (iii) forward Toffolis $\mathrm{CCX}_{a_i, b_i \to a_{i+1}}$ for $i = 0, \dots, n - 2$ followed by $\mathrm{CCX}_{a_{n-1}, b_{n-1} \to z}$ ($n$ Toffolis total)—by induction on $i$, after step $i$ wire $a_{i+1}$ holds $a_{i+1} \oplus c_{i+1}$ (using $a_i \oplus c_i$ and $a_i \oplus b_i$, since $a_i \oplus ((a_i \oplus c_i) \wedge (a_i \oplus b_i)) = \operatorname{maj}(a_i, b_i, c_i) = c_{i+1}$), and $z$ receives $z \oplus c_n$; (iv) downward sweep for $i = n - 1$ down to $1$ applying $\mathrm{CNOT}_{a_i \to b_i}$ ($n - 1$ CNOTs, producing $p_i \oplus (a_i \oplus c_i) = b_i \oplus c_i$ on $b_i$) and $\mathrm{CCX}_{a_{i-1}, b_{i-1} \to a_i}$ ($n - 1$ backward Toffolis, uncomputing $c_i$ from $a_i$); (v) $\mathrm{CNOT}_{a_i \to a_{i+1}}$ for $i = 1, \dots, n - 2$ ($n - 2$ CNOTs, restoring $a_2, \dots, a_{n-1}$); and (vi) $\mathrm{CNOT}_{a_i \to b_i}$ for $i = 0, \dots, n - 1$ ($n$ CNOTs, producing $s_i = a_i \oplus b_i \oplus c_i$ on $b_i$). Total counts: $n + (n - 1) = 2n - 1$ Toffolis and $(n - 1) + (n - 1) + (n - 1) + (n - 2) + n = 5n - 5$ CNOTs.

For (2), first apply $\mathrm{CNOT}_{a_{n-1} \to b_{n-1}}$ so wire $b_{n-1}$ holds $a_{n-1} \oplus b_{n-1}$, then apply circuit (1) to the lower $n - 1$ bits $(a_0, \dots, a_{n-2}, b_0, \dots, b_{n-2})$ using $z := b_{n-1}$ as the carry-out target (for $n = 2$, the $1$-bit carry-out circuit is $\mathrm{CCX}_{a_0, b_0 \to b_1}$ followed by $\mathrm{CNOT}_{a_0 \to b_0}$). Wire $b_{n-1}$ ends in $a_{n-1} \oplus b_{n-1} \oplus c_{n-1} = s_{n-1}$ while $(a_0, \dots, a_{n-1})$ are restored, using $2(n - 1) - 1 = 2n - 3$ Toffoli gates for every $n \ge 2$.

## Depends on

- [In-place ripple-carry addition and MAJ/UMA reversible gates](in-place-ripple-carry-addition-and-maj-uma-gates.md)
- [Cuccaro one-ancilla ripple-carry quantum adder](cuccaro-one-ancilla-ripple-carry-quantum-adder.md)

## Proof depends on

- [In-place ripple-carry addition and MAJ/UMA reversible gates](in-place-ripple-carry-addition-and-maj-uma-gates.md)

## Sources

- Y. Takahashi, S. Tani and N. Kunihiro, *Quantum addition circuits and unbounded fan-out*, Quantum Inf. Comput. 10 (2010), 872–890, Section 3. [https://doi.org/10.26421/QIC10.9-10-12](https://doi.org/10.26421/QIC10.9-10-12)
- T. Häner, M. Roetteler and K. M. Svore, *Factoring using $2n+2$ qubits with Toffoli based modular multiplication*, Quantum Inf. Comput. 17 (2017), 673–684, Section 2. [https://doi.org/10.26421/QIC17.7-8-7](https://doi.org/10.26421/QIC17.7-8-7)

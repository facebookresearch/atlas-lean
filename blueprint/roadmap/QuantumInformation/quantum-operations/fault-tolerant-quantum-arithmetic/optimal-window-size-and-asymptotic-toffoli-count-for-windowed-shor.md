# Optimal window sizing and $O(n^3 / \log^2 n)$ Toffoli count for windowed modular exponentiation

Choosing exponent and multiplicand window widths $c_e, c_m = \Theta(\log n)$ with $2^{c_e + c_m} = \Theta(n)$ balances QROM lookup cost against ripple-carry addition cost, reducing the Toffoli and $T$-count of $O(n)$-qubit schoolbook modular exponentiation from $\Theta(n^3)$ to $O(n^3 / \log^2 n)$.

Consider windowed modular exponentiation for an $n$-bit odd modulus $N$ ($n \ge 4$) and an $m$-bit exponent ($m = \Theta(n)$) using window widths $c_e, c_m \ge 1$, QROM unary-iteration lookups of size $2^{c_e + c_m}$, and linear-cost ($O(n)$ Toffoli) modular additions (for example, using Montgomery representation or coset representation to amortize modular reductions; Gidney–Ekerå 2021, Section 2).

**(Theorem, Gidney–Ekerå 2021, Section 2).**

**(1) Per-window-pair and total Toffoli cost.** Each of the $2 \lceil m / c_e \rceil \lceil n / c_m \rceil$ forward-and-uncompute lookup-add stages performs a QROM lookup of cost $O(2^{c_e + c_m})$ Toffoli (or temporary logical-AND) gates and an $n$-bit addition of cost $O(n)$ Toffoli gates (with lookup uncomputation costing $O(2^{(c_e + c_m)/2})$ via measurement-based phase-fixup QROM). The total Toffoli count is therefore

$$
N_{\mathrm{CCX}}(n, m; c_e, c_m) = \Theta\!\left(\frac{m n}{c_e c_m}\bigl(2^{c_e + c_m} + n\bigr)\right),
$$

using $O(n)$ logical qubits (specifically $3n + o(n)$ qubits including coset/carry-runway registers and lookup workspace).

**(2) Optimal window choice and logarithmic-squared speedup.** Choosing

$$
c_e = \left\lfloor \frac{1}{2}\log_2 n \right\rfloor, \qquad c_m = \left\lfloor \frac{1}{2}\log_2 n \right\rfloor \qquad \bigl(\text{so } 2^{c_e + c_m} \le n \text{ and } c_e c_m = \Theta(\log^2 n)\bigr)
$$

equilibrates the lookup term $2^{c_e + c_m} = \Theta(n)$ with the addition term $n$, reducing the total Toffoli count (and $T$-count) of $m = \Theta(n)$-bit modular exponentiation from $\Theta(n^3)$ to

$$
N_{\mathrm{CCX}}(n) = O\!\left(\frac{n^3}{\log^2 n}\right) \qquad \text{with } O(n) \text{ logical qubits.}
$$

## Proof sketch

There are $\lceil m / c_e \rceil$ exponent windows, each requiring one forward and one inverse out-of-place modular multiplication, and each multiplication iterates over $\lceil n / c_m \rceil$ multiplicand windows. Every stage executes one QROM lookup on $c_e + c_m$ address bits (at most $2^{c_e + c_m}$ logical-AND gates) plus one $n$-bit ripple-carry addition ($O(n)$ logical-AND gates). Substituting $c_e = c_m = \lfloor \frac{1}{2}\log_2 n \rfloor \ge 1$ gives $2^{c_e + c_m} \le n$, so each stage costs $O(n)$ logical-AND gates and the number of stages is $O(m n / \log^2 n) = O(n^2 / \log^2 n)$, yielding $O(n^3 / \log^2 n)$ total Toffoli / logical-AND gates while using only $O(n)$ qubits.

## Depends on

- [Windowed modular multiplication and exponentiation](windowed-modular-multiplication-and-exponentiation.md)
- [Quantum read-only memory (QROM) unary-iteration table lookup](qrom-unary-iteration-table-lookup.md)
- [Gidney $4n - 4$ $T$-gate ripple-carry quantum adder](gidney-4n-t-ripple-carry-quantum-adder.md)

## Proof depends on

- [Windowed modular multiplication and exponentiation](windowed-modular-multiplication-and-exponentiation.md)
- [Quantum read-only memory (QROM) unary-iteration table lookup](qrom-unary-iteration-table-lookup.md)
- [Gidney $4n - 4$ $T$-gate ripple-carry quantum adder](gidney-4n-t-ripple-carry-quantum-adder.md)

## Sources

- C. Gidney and M. Ekerå, *How to factor 2048 bit RSA integers in 8 hours using 20 million noisy qubits*, Quantum 5 (2021), 433, Section 2. [https://doi.org/10.22331/q-2021-04-15-433](https://doi.org/10.22331/q-2021-04-15-433)

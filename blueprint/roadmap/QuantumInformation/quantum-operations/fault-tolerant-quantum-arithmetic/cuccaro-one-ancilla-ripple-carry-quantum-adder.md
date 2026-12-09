# Cuccaro one-ancilla ripple-carry quantum adder

For every $n \ge 1$, cascading $n$ $\mathrm{MAJ}$ gates, one carry-out $\mathrm{CNOT}$, and $n$ $\mathrm{UMA}$ gates implements reversible in-place $n$-bit addition with carry-in and carry-out on $2n + 2$ qubits (one carry-in ancilla) using $2n$ Toffoli gates and linear depth.

Let $n \ge 1$ be an integer, and let $\mathrm{MAJ}$ and $\mathrm{UMA}$ be the three-qubit majority and unmajority-and-add gates acting on wires $(c_0, a_0, \dots, a_{n-1}, b_0, \dots, b_{n-1}, z)$.

**(Theorem, Cuccaro–Draper–Kutin–Moulton construction, analyzed in Takahashi–Tani–Kunihiro 2010 and Gidney 2018).**

**(1) Exact ripple-carry addition with carry-in and carry-out.** The circuit consisting of:

- forward carry sweep $\mathrm{MAJ}(c_0, b_0, a_0)$ followed by $\mathrm{MAJ}(a_{i-1}, b_i, a_i)$ for $i = 1, \dots, n - 1$;
- carry copy $\mathrm{CNOT}_{a_{n-1} \to z}$;
- reverse uncomputation and sum sweep $\mathrm{UMA}(a_{i-1}, b_i, a_i)$ for $i = n - 1, \dots, 1$ followed by $\mathrm{UMA}(c_0, b_0, a_0)$

implements the exact in-place $n$-bit adder $|c_0, a, b, z\rangle \mapsto |c_0, a, (a + b + c_0) \bmod 2^n, z \oplus c_n\rangle$ using $2n + 2$ qubits ($1$ clean ancilla qubit when $c_0 = 0$), exactly $2n$ Toffoli gates, size $6n + 1$ and depth $6n + 1$ (Takahashi–Tani–Kunihiro 2010, Table 1).

## Depends on

- [In-place ripple-carry addition and MAJ/UMA reversible gates](in-place-ripple-carry-addition-and-maj-uma-gates.md)

## Proof depends on

- [In-place ripple-carry addition and MAJ/UMA reversible gates](in-place-ripple-carry-addition-and-maj-uma-gates.md)

## Sources

- Y. Takahashi, S. Tani and N. Kunihiro, *Quantum addition circuits and unbounded fan-out*, Quantum Inf. Comput. 10 (2010), 872–890, Section 2. [https://doi.org/10.26421/QIC10.9-10-12](https://doi.org/10.26421/QIC10.9-10-12)
- C. Gidney, *Halving the cost of quantum addition*, Quantum 2 (2018), 74, Section 1. [https://doi.org/10.22331/q-2018-06-18-74](https://doi.org/10.22331/q-2018-06-18-74)
- T. Häner, M. Roetteler and K. M. Svore, *Factoring using $2n+2$ qubits with Toffoli based modular multiplication*, Quantum Inf. Comput. 17 (2017), 673–684, Section 2. [https://doi.org/10.26421/QIC17.7-8-7](https://doi.org/10.26421/QIC17.7-8-7)

# Qubit-count and bounded-fan-in gate/depth lower bounds for reversible arithmetic

By unitarity and light-cone counting over bounded-fan-in ($\le k$) gates, reversible in-place $n$-bit addition requires at least $2n$ qubits, controlled modular multiplication requires at least $n + 1$ qubits, and any circuit computing the top carry bit of $n$-bit addition requires at least $\lceil(2n - 1)/(k - 1)\rceil$ gates and depth $\lceil \log_k(2n) \rceil$.

Let $n \ge 1$ and $k \ge 2$ be integers, and consider quantum (or reversible classical) circuits acting on $Q$ qubits composed of gates each acting on at most $k$ qubits (for standard $\{\mathrm{CNOT}, \mathrm{CCX}\}$ or Clifford+$T$ circuits, $k = 3$ or $k = 2$).

**(Theorem, Elementary Dimension and Light-Cone Lower Bounds).**

**(1) Unitary qubit-count lower bounds.**

- Any unitary realizing in-place $n$-bit addition $|a\rangle |b\rangle \mapsto |a\rangle |(a + b) \bmod 2^n\rangle$ acts faithfully on $2^{2n}$ orthogonal computational basis states and therefore requires $Q \ge 2n$ qubits (attained with equality by the Takahashi–Tani–Kunihiro adder).
- Any unitary realizing controlled modular multiplication $|c\rangle |y\rangle \mapsto |c\rangle |a^c y \bmod N\rangle$ ($c \in \{0, 1\}$, $0 \le y < N$, $2^{n-1} \le N < 2^n$) acts faithfully on $2N \ge 2^n$ orthogonal basis states (and $2N > 2^n$ for every $N > 2^{n-1}$), requiring $Q \ge n + 1$ qubits for odd $N \ge 3$ ($2^{n-1} < N < 2^n$).
- (Register-layout remark: specifying an *out-of-place* interface $|a\rangle |b\rangle |0\rangle^{\otimes n} \mapsto |a\rangle |b\rangle |(a + b) \bmod 2^n\rangle$ fixes $3n$ I/O wires by contract rather than by Hilbert-space dimension.)

**(2) Bounded-fan-in gate-count and depth lower bounds for $n$-bit addition.** Because the high-order carry bit $c_n = \lfloor (a + b) / 2^n \rfloor$ depends nontrivially on every one of the $2n$ input bits $(a_0, \dots, a_{n-1}, b_0, \dots, b_{n-1})$, any circuit of $G$ gates of arity at most $k$ and depth $D$ computing $c_n$ on an output wire satisfies

$$
G \ge \left\lceil \frac{2n - 1}{k - 1} \right\rceil = \Omega(n), \qquad D \ge \lceil \log_k(2n) \rceil = \Omega(\log n).
$$

## Proof sketch

Part (1) follows from Hilbert-space dimension: a unitary on $Q$ qubits maps orthonormal basis vectors to orthonormal vectors in $\mathbb{C}^{2^Q}$, so $M$ distinct orthogonal inputs require $2^Q \ge M$, i.e. $Q \ge \lceil \log_2 M \rceil$ (giving $Q \ge 2n$ for $M = 2^{2n}$ and $Q \ge n + 1$ for $M = 2N > 2^n$ when $N > 2^{n-1}$).

For (2), trace the backward causal light cone of the output wire carrying $c_n$: at depth $0$ it contains $1$ wire; each $k$-qubit gate adds at most $k - 1$ new wires, and each layer of depth multiplies the light-cone size by at most $k$. To verify sensitivity on every input bit $a_i$ and $b_i$ ($0 \le i \le n - 1$): for bit $a_i$, set $a = 2^n - 1 - 2^i$ and $b = 2^i$ ($a + b = 2^n - 1 \implies c_n = 0$), where flipping $a_i$ from $0$ to $1$ gives $a + b = 2^n + 2^i - 1 \implies c_n = 1$; symmetrically for bit $b_i$, set $a = 2^n - 1$ and $b = 0$ ($a + b = 2^n - 1 \implies c_n = 0$), where flipping $b_i$ from $0$ to $1$ gives $a + b = 2^n + 2^i - 1 \implies c_n = 1$. Hence all $2n$ input wires must lie in the light cone, forcing $1 + G(k - 1) \ge 2n$ and $k^D \ge 2n$.

## Depends on

- [In-place ripple-carry addition and MAJ/UMA reversible gates](in-place-ripple-carry-addition-and-maj-uma-gates.md)
- [Reversible modular adder](../../../ComputerScience/quantum-algorithms/reversible-modular-adder.md)

## Proof depends on

- [In-place ripple-carry addition and MAJ/UMA reversible gates](in-place-ripple-carry-addition-and-maj-uma-gates.md)

## Sources

- M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, 10th Anniversary Ed., Cambridge University Press, 2010, Chapter 4. [https://doi.org/10.1017/CBO9780511976667](https://doi.org/10.1017/CBO9780511976667)
- Y. Takahashi, S. Tani and N. Kunihiro, *Quantum addition circuits and unbounded fan-out*, Quantum Inf. Comput. 10 (2010), 872–890, Sections 2–3. [https://doi.org/10.26421/QIC10.9-10-12](https://doi.org/10.26421/QIC10.9-10-12)
- T. Häner, M. Roetteler and K. M. Svore, *Factoring using $2n+2$ qubits with Toffoli based modular multiplication*, Quantum Inf. Comput. 17 (2017), 673–684. [https://doi.org/10.26421/QIC17.7-8-7](https://doi.org/10.26421/QIC17.7-8-7)

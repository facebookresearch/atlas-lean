# Optimal block-Hamiltonian simulation

From an $(\alpha, a, 0)$-block-encoding of $H$, QSVT implements a $(1, a + 2, \varepsilon)$-block-encoding of $e^{itH}$ with $3r(e\alpha|t|/2, \varepsilon/6)$ uses of the block-encoding, which is $\Theta\bigl(\alpha|t| + \frac{\log(1/\varepsilon)}{\log(e + \log(1/\varepsilon)/(\alpha|t|))}\bigr)$.

For $t > 0$ and $\delta \in (0, 1)$, let $r(t, \delta) \ge t$ be the unique real solution of $\delta = (t/r)^r$.

**Theorem.** (Low–Chuang; Gilyén–Su–Low–Wiebe 2019, full version arXiv:1806.01838v1, Theorem 58 and Lemma 59) Let $t \in \mathbb{R} \setminus \{0\}$, $\varepsilon \in (0, 1)$, and let $U$ be an $(\alpha, a, 0)$-block-encoding of a Hamiltonian $H$. Then one can implement a unitary $V$ that is a $(1, a + 2, \varepsilon)$-block-encoding of $e^{itH}$, using $3r\bigl(\frac{e\alpha|t|}{2}, \frac{\varepsilon}{6}\bigr)$ uses of $U$ or its inverse, $3$ uses of controlled-$U$ or its inverse, $O\bigl(a\,r\bigl(\frac{e\alpha|t|}{2}, \frac{\varepsilon}{6}\bigr)\bigr)$ two-qubit gates and $O(1)$ ancilla qubits. Moreover $r(t, \delta) = \Theta\bigl(t + \frac{\ln(1/\delta)}{\ln(e + \ln(1/\delta)/t)}\bigr)$.

## Proof sketch

Combine the even real polynomial $\frac{\varepsilon}{6}$-approximating $\cos(\alpha t x)$ with the odd polynomial $\frac{\varepsilon}{6}$-approximating $i\sin(\alpha t x)$ by QSVT and a one-qubit linear combination, and boost the resulting subnormalized block-encoding with robust oblivious amplitude amplification.

## Depends on

- [Jacobi–Anger expansion and optimal QSVT Hamiltonian simulation](jacobi-anger-expansion-and-optimal-qsvt-hamiltonian-simulation.md)

## Proof depends on

- [Jacobi–Anger expansion and optimal QSVT Hamiltonian simulation](jacobi-anger-expansion-and-optimal-qsvt-hamiltonian-simulation.md)
- [Robust oblivious amplitude amplification](robust-oblivious-amplitude-amplification.md)

## Sources

- G. H. Low and I. L. Chuang, *Optimal Hamiltonian simulation by quantum signal processing*, Phys. Rev. Lett. 118 (2017), 010501, equations (1)–(6). <https://doi.org/10.1103/PhysRevLett.118.010501>
- A. Gilyén, Y. Su, G. H. Low and N. Wiebe, *Quantum singular value transformation and beyond: exponential improvements for quantum matrix arithmetics*, Proc. 51st Annual ACM STOC (2019), 193–204 (full version arXiv:1806.01838v1, Theorem 58 and Lemma 59). <https://doi.org/10.1145/3313276.3316366>

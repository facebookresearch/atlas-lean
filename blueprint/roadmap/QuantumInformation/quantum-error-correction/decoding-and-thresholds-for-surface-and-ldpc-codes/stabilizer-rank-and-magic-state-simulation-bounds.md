# Stabilizer rank and classical simulation of Clifford + T circuits

The stabilizer rank $\chi(|\psi\rangle)$ is the minimum number of stabilizer states spanning $|\psi\rangle$; for $t$ copies of $|T\rangle$, the six-qubit bound $\chi(|T\rangle^{\otimes 6}) \le 7$ gives $\chi(|T\rangle^{\otimes t}) = O(2^{\alpha t})$ ($\alpha = \frac{\log_2 7}{6} \approx 0.4679$), which Bravyi and Gosset use to estimate output probabilities of Clifford+$T$ circuits in time exponential only in the $T$-count; how $\chi(|T\rangle^{\otimes t})$ actually grows is unresolved.

Let $|T\rangle = \frac{1}{\sqrt{2}}(|0\rangle + e^{i\pi/4}|1\rangle)$ be the single-qubit $T$-gate magic state. For any $n$-qubit pure state $|\psi\rangle \in (\mathbb{C}^2)^{\otimes n}$, its *exact stabilizer rank* $\chi(|\psi\rangle)$ is the smallest positive integer $r$ such that $|\psi\rangle = \sum_{j=1}^r c_j |\phi_j\rangle$ for complex scalars $c_j \in \mathbb{C}$ and $n$-qubit stabilizer states $|\phi_j\rangle$.

(Bravyi–Smith–Smolin 2016; Bravyi–Gosset 2016; Bravyi–Browne–Calpin–Campbell–Gosset–Howard 2019)

**(1) Exponential stabilizer-rank upper bound and what is known below it.** (Bravyi–Smith–Smolin 2016, Sections I and II; Bravyi–Gosset 2016; Bravyi et al. 2019, Sections 1 and 2.1) Six copies of the magic state admit an exact decomposition into $7$ stabilizer states, improving on the trivial bound $2^6 = 64$: Bravyi, Smith and Smolin found $\chi(|H\rangle^{\otimes 6}) \le 7$ by a numerical search, for $|H\rangle = \cos(\pi/8)|0\rangle + \sin(\pi/8)|1\rangle$, which is equivalent to $|T\rangle$ modulo Clifford gates, and they believe their bounds for up to six copies to be tight. Since a tensor product of stabilizer states is a stabilizer state, the rank $\chi_t$ of the $t$-fold tensor power satisfies $\chi_{t+s} \le \chi_t \chi_s$, and $\chi_6 \le 7$ gives the exponent $\log_2(7)/6 \approx 0.468$; Bravyi and Gosset accordingly take

$$
\chi\bigl(|T\rangle^{\otimes t}\bigr) = O\!\left(2^{\alpha t}\right), \qquad \alpha = \frac{\log_2 7}{6} \approx 0.4679 < 1.
$$

(Approximate stabilizer rank: Bravyi and Gosset approximate $|T\rangle^{\otimes t}$ to fidelity at least $1 - \delta$ by superpositions of $O(2^{\gamma t}\delta^{-1})$ stabilizer states with $\gamma \le -2\log_2\cos(\pi/8) \approx 0.228$; Bravyi et al. 2019, Section 2.1, Eq. (6), reproduce this for their approximate rank $\chi_\delta$, the least exact stabilizer rank of a state within norm distance $\delta$ of $|T\rangle^{\otimes t}$, as $\chi_\delta(|T\rangle^{\otimes t}) \le O(\delta^{-2}\cos(\pi/8)^{-2t})$.)

The growth of $\chi(|T\rangle^{\otimes t})$ is unresolved. The best known lower bound is $\Omega(t^{1/2})$, proved by Bravyi, Smith and Smolin, who conjecture that the rank of $|H\rangle^{\otimes t}$ is at least $2^{\Omega(t)}$; Bravyi et al. 2019 write that exponential growth of the exact or approximate rank "should be expected" but that they "have no techniques for proving unconditional super-polynomial lower bounds".

**(2) Classical simulation of Clifford+$T$ circuits.** (Bravyi–Gosset 2016, equations (1)–(4)) Each $T$-gate can be implemented by stabilizer operations consuming one copy of $|T\rangle$ (Bravyi et al. 2019, Section 1). Consider an $n$-qubit circuit of $c$ Clifford gates ($H$, $S$, CNOT) and $t$ $T$-gates applied to $|0^n\rangle$, with $w$ output qubits measured in the standard basis, and let $P_{\mathrm{out}}(x)$ be the probability of the output string $x$. Bravyi and Gosset give:

- a Monte Carlo algorithm that approximates $P_{\mathrm{out}}(x)$ for a given $x$ with relative error $\epsilon$ and failure probability $p_f$ in time $O\bigl((w + t)(c + t) + (n + t)^3 + 2^{\beta t} t^3 \epsilon^{-2} \log(p_f^{-1})\bigr)$, for any exponent $\beta$ with $\chi(|T\rangle^{\otimes t}) = O(2^{\beta t})$, so $\beta = \alpha$ is allowed;
- an algorithm that samples $x$ from a distribution $\epsilon$-close to $P_{\mathrm{out}}$ in $L^1$ norm in time $\tilde{O}\bigl(w(w + t)(c + t) + w(n + t)^3 + 2^{\gamma t} t^3 w^3 \epsilon^{-4}\bigr)$, the $\tilde{O}$ hiding a factor logarithmic in $w$ and $\epsilon^{-1}$, with $\gamma \le -2\log_2\cos(\pi/8) \approx 0.228$.

Both run times grow with the Clifford-gate count $c$ and are exponential only in the $T$-count, extending Gottesman–Knill simulation to circuits with moderate $T$-count.

## Expansion

Derived here; no cited source states it. For every integer $t \ge 1$, $\chi(|T\rangle^{\otimes t}) \le 7^{\lceil t/6 \rceil}$. Clifford unitaries map stabilizer states to stabilizer states, so $\chi$ is invariant under them, and $|T\rangle^{\otimes s}$ has the same rank as $|H\rangle^{\otimes s}$. Splitting the $t$ copies into $\lceil t/6 \rceil$ blocks of at most six, each block has rank at most $7$ by the bounds of Bravyi, Smith and Smolin ($\chi(|H\rangle) = 2$ and $\chi_s \le 2, 3, 4, 6, 7$ for $s = 2, \dots, 6$), and submultiplicativity gives the claim.

## Depends on

- [Gottesman–Knill theorem](../../../TheoryOfComputation/randomized-and-quantum-complexity/bounded-error-quantum-polynomial-time-bqp/gottesmanknill-theorem.md)
- [Magic states](../fault-tolerant-gates/magic-state.md)
- [The Clifford group is generated by $H$, $S$ and CNOT](../clifford-group/clifford-group-is-generated-by-h-s-and-cnot.md)

## Proof depends on

- [Gottesman–Knill theorem](../../../TheoryOfComputation/randomized-and-quantum-complexity/bounded-error-quantum-polynomial-time-bqp/gottesmanknill-theorem.md)

## Sources

- S. Bravyi, G. Smith and J. A. Smolin, *Trading classical and quantum computational resources*, Phys. Rev. X 6 (2016), 021043, Section I (after Theorem 4) and Section II (the discussion of the asymptotic scaling of the stabilizer rank), as read in arXiv:1506.01396v1 (ar5iv HTML rendering). <https://doi.org/10.1103/PhysRevX.6.021043>
- S. Bravyi and D. Gosset, *Improved classical simulation of quantum circuits dominated by Clifford gates*, Phys. Rev. Lett. 116 (2016), 250501, equations (1)–(4) and the text around them, as read in arXiv:1601.07601v3 (ar5iv HTML rendering). <https://doi.org/10.1103/PhysRevLett.116.250501>
- S. Bravyi, D. Browne, P. Calpin, E. Campbell, D. Gosset and M. Howard, *Simulation of quantum circuits by low-rank stabilizer decompositions*, Quantum 3 (2019), 181, Section 1 and Section 2.1 (Definitions 1 and 2, Eq. (6) and the discussion after it), as read in arXiv:1808.00128v2 (ar5iv HTML rendering). <https://doi.org/10.22331/q-2019-09-02-181>

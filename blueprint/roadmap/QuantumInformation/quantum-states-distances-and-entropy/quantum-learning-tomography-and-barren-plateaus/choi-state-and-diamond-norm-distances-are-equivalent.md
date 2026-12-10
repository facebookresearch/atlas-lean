# Choi-state and diamond-norm distances are equivalent up to the dimension

For channels on $\mathbb{C}^d$, the trace distance of the normalized Choi states and the diamond-norm distance agree up to a factor $d$: $\|\rho_{\Phi_1} - \rho_{\Phi_2}\|_1 \le \|\Phi_1 - \Phi_2\|_\diamond \le d\|\rho_{\Phi_1} - \rho_{\Phi_2}\|_1$.

Let $\Phi : \mathcal{L}(\mathbb{C}^d) \to \mathcal{L}(\mathbb{C}^d)$ ($d \ge 2$) be a quantum channel of Kraus rank at most $r \in \{1, \dots, d^2\}$, with normalized Choi–Jamiołkowski density operator

$$
\rho_\Phi = (\mathrm{id}_d \otimes \Phi)\bigl(|\Phi_d\rangle\langle\Phi_d|\bigr) \in \mathcal{D}(\mathbb{C}^d \otimes \mathbb{C}^d), \qquad |\Phi_d\rangle = \frac{1}{\sqrt{d}} \sum_{i=1}^{d} |i\rangle \otimes |i\rangle.
$$

For any Hermiticity-preserving superoperator $\Delta : \mathcal{L}(\mathbb{C}^d) \to \mathcal{L}(\mathbb{C}^d)$, its *diamond norm* is $\|\Delta\|_\diamond = \sup_{\|\sigma\|_1 = 1} \|(\mathrm{id}_d \otimes \Delta)(\sigma)\|_1$ (attained on pure bipartite states $|\psi\rangle\langle\psi| \in \mathcal{D}(\mathbb{C}^d \otimes \mathbb{C}^d)$).

(Watrous 2018, Section 3.3) For any two quantum channels $\Phi_1, \Phi_2 : \mathcal{L}(\mathbb{C}^d) \to \mathcal{L}(\mathbb{C}^d)$,

$$
\bigl\|\rho_{\Phi_1} - \rho_{\Phi_2}\bigr\|_1 \le \bigl\|\Phi_1 - \Phi_2\bigr\|_\diamond \le d\,\bigl\|\rho_{\Phi_1} - \rho_{\Phi_2}\bigr\|_1.
$$

Both inequalities are tight: the left inequality is attained by the identity channel versus the completely depolarizing channel $\rho \mapsto I/d$, and the right inequality is attained by the measure-and-prepare channels $\Phi_1(\rho) = \sum_{i=0}^{d-1} \langle i|\rho|i\rangle |i\rangle\langle i|$ and $\Phi_2(\rho) = \langle 0|\rho|0\rangle |1\rangle\langle 1| + \sum_{i=1}^{d-1} \langle i|\rho|i\rangle |i\rangle\langle i|$, which differ only on $|0\rangle\langle 0|$.

## Proof sketch

The lower bound $\|\rho_{\Phi_1} - \rho_{\Phi_2}\|_1 \le \|\Phi_1 - \Phi_2\|_\diamond$ follows by evaluating the diamond norm on $|\Phi_d\rangle\langle\Phi_d|$. For the upper bound, any unit bipartite vector $|\psi\rangle = (M \otimes I)|\Phi_d\rangle$ satisfies $\operatorname{Tr}(M^\dagger M) = d$, so $\|M\| \le \sqrt{d}$ and therefore $\|(\mathrm{id} \otimes (\Phi_1 - \Phi_2))(|\psi\rangle\langle\psi|)\|_1 = \|(M \otimes I)(\rho_{\Phi_1} - \rho_{\Phi_2})(M^\dagger \otimes I)\|_1 \le \|M\|^2 \|\rho_{\Phi_1} - \rho_{\Phi_2}\|_1 \le d \|\rho_{\Phi_1} - \rho_{\Phi_2}\|_1$; taking the supremum over unit $|\psi\rangle$ gives $\|\Phi_1 - \Phi_2\|_\diamond \le d\|\rho_{\Phi_1} - \rho_{\Phi_2}\|_1$.

## Depends on

- [Quantum channel](../../quantum-operations/quantum-channel.md)
- [Bell basis and maximally entangled states](../../quantum-foundations/bell-basis-and-maximally-entangled-states.md)

## Proof depends on

- [Trace norm and trace distance](../density-matrices-and-fidelity/trace-norm-and-trace-distance.md)

## Sources

- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018 (author copy), Section 3.3, Theorem 3.46 and Proposition 3.44. <https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf>

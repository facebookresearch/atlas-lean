# Quantum process tomography and diamond-norm channel learning

For $d$-dimensional channels, the normalized Choi state satisfies $\|\rho_{\Phi_1} - \rho_{\Phi_2}\|_1 \le \|\Phi_1 - \Phi_2\|_\diamond \le d\|\rho_{\Phi_1} - \rho_{\Phi_2}\|_1$, so Choi-state tomography learns a Kraus-rank-$r$ channel in $O(d^2 r / \varepsilon^2)$ uses for Choi trace distance $\varepsilon$ and $O(d^4 r / \varepsilon^2)$ uses for diamond-norm error $\varepsilon$.

Let $\Phi : \mathcal{L}(\mathbb{C}^d) \to \mathcal{L}(\mathbb{C}^d)$ ($d \ge 2$) be a quantum channel of Kraus rank at most $r \in \{1, \dots, d^2\}$, with normalized Choi–Jamiołkowski density operator

$$
\rho_\Phi = (\mathrm{id}_d \otimes \Phi)\bigl(|\Phi_d\rangle\langle\Phi_d|\bigr) \in \mathcal{D}(\mathbb{C}^d \otimes \mathbb{C}^d), \qquad |\Phi_d\rangle = \frac{1}{\sqrt{d}} \sum_{i=1}^{d} |i\rangle \otimes |i\rangle.
$$

For any Hermiticity-preserving superoperator $\Delta : \mathcal{L}(\mathbb{C}^d) \to \mathcal{L}(\mathbb{C}^d)$, its *diamond norm* is $\|\Delta\|_\diamond = \sup_{\|\sigma\|_1 = 1} \|(\mathrm{id}_d \otimes \Delta)(\sigma)\|_1$ (attained on pure bipartite states $|\psi\rangle\langle\psi| \in \mathcal{D}(\mathbb{C}^d \otimes \mathbb{C}^d)$).

**(1) Choi–diamond norm equivalence.** (Watrous 2018, Section 3.3) For any two quantum channels $\Phi_1, \Phi_2 : \mathcal{L}(\mathbb{C}^d) \to \mathcal{L}(\mathbb{C}^d)$,

$$
\bigl\|\rho_{\Phi_1} - \rho_{\Phi_2}\bigr\|_1 \le \bigl\|\Phi_1 - \Phi_2\bigr\|_\diamond \le d\,\bigl\|\rho_{\Phi_1} - \rho_{\Phi_2}\bigr\|_1.
$$

Both inequalities are tight: the left inequality is attained by the identity channel versus the completely depolarizing channel $\rho \mapsto I/d$, and the right inequality is attained by the measure-and-prepare channels $\Phi_1(\rho) = \sum_{i=0}^{d-1} \langle i|\rho|i\rangle |i\rangle\langle i|$ and $\Phi_2(\rho) = \langle 0|\rho|0\rangle |1\rangle\langle 1| + \sum_{i=1}^{d-1} \langle i|\rho|i\rangle |i\rangle\langle i|$, which differ only on $|0\rangle\langle 0|$.

**(2) Choi-state process tomography upper bounds.** Preparing $n$ copies of $\rho_\Phi$ by applying $\mathrm{id}_d \otimes \Phi$ to maximally entangled states $|\Phi_d\rangle$ and running sample-optimal collective state tomography on $\mathbb{C}^{d^2}$ (dimension $d^2$, rank $r \le d^2$) estimates $\rho_\Phi$ to trace distance $\varepsilon \in (0, 1/2)$ with constant probability using $n = O(d^2 r / \varepsilon^2)$ channel uses (in particular, $O(d^4 / \varepsilon^2)$ for general channels). By (1), setting Choi trace-distance accuracy to $\varepsilon / (2d)$ achieves worst-case diamond-norm accuracy $\|\hat{\Phi} - \Phi\|_\diamond \le \varepsilon$ using

$$
n = O\!\left(\frac{d^4 r}{\varepsilon^2}\right) \le O\!\left(\frac{d^6}{\varepsilon^2}\right)
$$

non-adaptive channel uses.

## Proof sketch

The lower bound $\|\rho_{\Phi_1} - \rho_{\Phi_2}\|_1 \le \|\Phi_1 - \Phi_2\|_\diamond$ follows by evaluating the diamond norm on $|\Phi_d\rangle\langle\Phi_d|$. For the upper bound, any unit bipartite vector $|\psi\rangle = (M \otimes I)|\Phi_d\rangle$ satisfies $\operatorname{Tr}(M^\dagger M) = d$, so $\|M\| \le \sqrt{d}$ and therefore $\|(\mathrm{id} \otimes (\Phi_1 - \Phi_2))(|\psi\rangle\langle\psi|)\|_1 = \|(M \otimes I)(\rho_{\Phi_1} - \rho_{\Phi_2})(M^\dagger \otimes I)\|_1 \le \|M\|^2 \|\rho_{\Phi_1} - \rho_{\Phi_2}\|_1 \le d \|\rho_{\Phi_1} - \rho_{\Phi_2}\|_1$; taking the supremum over unit $|\psi\rangle$ gives $\|\Phi_1 - \Phi_2\|_\diamond \le d\|\rho_{\Phi_1} - \rho_{\Phi_2}\|_1$. Substituting dimension $d^2$ and rank $r$ into collective state tomography complexity yields (2).

## Depends on

- [Sample-optimal collective quantum state tomography](collective-quantum-state-tomography-sample-complexity.md)
- [Quantum channel](../../quantum-operations/quantum-channel.md)
- [Bell basis and maximally entangled states](../../quantum-foundations/bell-basis-and-maximally-entangled-states.md)

## Proof depends on

- [Sample-optimal collective quantum state tomography](collective-quantum-state-tomography-sample-complexity.md)
- [Trace norm and trace distance](../density-matrices-and-fidelity/trace-norm-and-trace-distance.md)

## Sources

- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018 (author copy), Section 3.3, Theorem 3.46 and Proposition 3.44. <https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf>
- R. O'Donnell and J. Wright, *Efficient quantum tomography*, Proc. 48th Annual ACM STOC (2016), 899–912, Section 1. <https://doi.org/10.1145/2897518.2897544>
- J. Haah, A. W. Harrow, Z. Ji, X. Wu and N. Yu, *Sample-optimal tomography of quantum states*, IEEE Trans. Inform. Theory 63 (2017), 5628–5641, Section I. <https://doi.org/10.1109/TIT.2017.2719044>

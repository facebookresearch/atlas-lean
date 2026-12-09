# Quantum process tomography and diamond-norm channel learning

Choi-state tomography learns a Kraus-rank-$r$ channel on $\mathbb{C}^d$ in $O(d^2 r / \varepsilon^2)$ uses for Choi trace distance $\varepsilon$ and $O(d^4 r / \varepsilon^2)$ uses for diamond-norm error $\varepsilon$.

Let $\Phi : \mathcal{L}(\mathbb{C}^d) \to \mathcal{L}(\mathbb{C}^d)$ ($d \ge 2$) be a quantum channel of Kraus rank at most $r \in \{1, \dots, d^2\}$, with normalized Choi–Jamiołkowski density operator

$$
\rho_\Phi = (\mathrm{id}_d \otimes \Phi)\bigl(|\Phi_d\rangle\langle\Phi_d|\bigr) \in \mathcal{D}(\mathbb{C}^d \otimes \mathbb{C}^d), \qquad |\Phi_d\rangle = \frac{1}{\sqrt{d}} \sum_{i=1}^{d} |i\rangle \otimes |i\rangle.
$$

For any Hermiticity-preserving superoperator $\Delta : \mathcal{L}(\mathbb{C}^d) \to \mathcal{L}(\mathbb{C}^d)$, its *diamond norm* is $\|\Delta\|_\diamond = \sup_{\|\sigma\|_1 = 1} \|(\mathrm{id}_d \otimes \Delta)(\sigma)\|_1$ (attained on pure bipartite states $|\psi\rangle\langle\psi| \in \mathcal{D}(\mathbb{C}^d \otimes \mathbb{C}^d)$).

Preparing $n$ copies of $\rho_\Phi$ by applying $\mathrm{id}_d \otimes \Phi$ to maximally entangled states $|\Phi_d\rangle$ and running sample-optimal collective state tomography on $\mathbb{C}^{d^2}$ (dimension $d^2$, rank $r \le d^2$) estimates $\rho_\Phi$ to trace distance $\varepsilon \in (0, 1/2)$ with constant probability using $n = O(d^2 r / \varepsilon^2)$ channel uses (in particular, $O(d^4 / \varepsilon^2)$ for general channels). By (1), setting Choi trace-distance accuracy to $\varepsilon / (2d)$ achieves worst-case diamond-norm accuracy $\|\hat{\Phi} - \Phi\|_\diamond \le \varepsilon$ using

$$
n = O\!\left(\frac{d^4 r}{\varepsilon^2}\right) \le O\!\left(\frac{d^6}{\varepsilon^2}\right)
$$

non-adaptive channel uses.

## Proof sketch

Preparing $\rho_\Phi$ costs one channel use per copy, and collective tomography of a rank-$r$ state on $\mathbb{C}^{d^2}$ needs $O(d^2 r / \varepsilon^2)$ copies. The diamond-norm bound follows from the Choi–diamond equivalence with Choi accuracy $\varepsilon/(2d)$.

## Depends on

- [Sample-efficient collective quantum state tomography](collective-quantum-state-tomography-sample-complexity.md)
- [Choi-state and diamond-norm distances are equivalent up to the dimension](choi-state-and-diamond-norm-distances-are-equivalent.md)
- [Quantum channel](../../quantum-operations/quantum-channel.md)
- [Bell basis and maximally entangled states](../../quantum-foundations/bell-basis-and-maximally-entangled-states.md)

## Proof depends on

- [Sample-efficient collective quantum state tomography](collective-quantum-state-tomography-sample-complexity.md)
- [Choi-state and diamond-norm distances are equivalent up to the dimension](choi-state-and-diamond-norm-distances-are-equivalent.md)

## Sources

- J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018 (author copy), Section 3.3, Theorem 3.46 and Proposition 3.44. <https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf>
- R. O'Donnell and J. Wright, *Efficient quantum tomography*, Proc. 48th Annual ACM STOC (2016), 899–912, Section 1. <https://doi.org/10.1145/2897518.2897544>
- J. Haah, A. W. Harrow, Z. Ji, X. Wu and N. Yu, *Sample-optimal tomography of quantum states*, IEEE Trans. Inform. Theory 63 (2017), 5628–5641, Section I. <https://doi.org/10.1109/TIT.2017.2719044>

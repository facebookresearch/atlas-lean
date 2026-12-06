# Linear combination of unitaries (LCU): PREPARE and SELECT oracles

To represent $A = \sum_{j=0}^{m-1} \alpha_j U_j$ ($\alpha_j > 0$, $\alpha = \sum_j \alpha_j$), LCU pairs a preparation unitary $\mathrm{PREP}|0^b\rangle = \sum_j \sqrt{\alpha_j/\alpha}|j\rangle$ with $\mathrm{SELECT} = \sum_j |j\rangle\langle j| \otimes U_j$, giving an exact $(\alpha, b, 0)$-block-encoding $\mathrm{PREP}^\dagger\,\mathrm{SELECT}\,\mathrm{PREP}$.

Let $\mathcal{H}$ be a finite-dimensional complex Hilbert space, let $m \ge 1$ and $b = \lceil \log_2 m \rceil$ (with ancilla space $\mathcal{H}_B = (\mathbb{C}^2)^{\otimes b}$ of dimension $2^b \ge m$), let $U_0, \dots, U_{m-1} \in U(\mathcal{H})$ be unitaries, and let $\alpha_0, \dots, \alpha_{m-1} > 0$ be positive weights (absorbing any phase of a complex coefficient into $U_j$) with $\ell_1$-norm $\alpha = \sum_{j=0}^{m-1} \alpha_j > 0$. Define the target operator $A = \sum_{j=0}^{m-1} \alpha_j U_j$.

**(1) State-preparation oracle ($\mathrm{PREP}$).** (Childs–Wiebe 2012, Section 2; Berry et al. 2015) A unitary $\mathrm{PREP} \in U(\mathcal{H}_B)$ satisfying

$$
\mathrm{PREP}\,|0^b\rangle = \sum_{j=0}^{m-1} \sqrt{\frac{\alpha_j}{\alpha}}\, |j\rangle.
$$

(More generally, for approximate state preparation with complex coefficients $\beta_j \in \mathbb{C}$, a *state-preparation pair* $(P_L, P_R)$ satisfies $\sum_j |\beta_j - \alpha \langle j | P_L | 0^b \rangle^* \langle j | P_R | 0^b \rangle| \le \varepsilon_1$, Gilyén–Su–Low–Wiebe 2019, Definition 51.)

**(2) Controlled-unitary selector ($\mathrm{SELECT}$).** A unitary $\mathrm{SELECT} \in U(\mathcal{H}_B \otimes \mathcal{H})$ satisfying

$$
\mathrm{SELECT}\,\bigl(|j\rangle \otimes |\psi\rangle\bigr) = |j\rangle \otimes \bigl(U_j |\psi\rangle\bigr) \qquad \forall\, 0 \le j < m,\; |\psi\rangle \in \mathcal{H}.
$$

Then $W = (\mathrm{PREP}^\dagger \otimes I_{\mathcal{H}})\,\mathrm{SELECT}\,(\mathrm{PREP} \otimes I_{\mathcal{H}})$ satisfies $(\langle 0^b| \otimes I_{\mathcal{H}})\,W\,(|0^b\rangle \otimes I_{\mathcal{H}}) = A / \alpha$, so $W$ is an exact $(\alpha, b, 0)$-block-encoding of $A$ succeeding on $|0^b\rangle \otimes |\psi\rangle$ with probability $\|A|\psi\rangle\|^2 / \alpha^2$.

## Depends on

- [Block encoding](../../../ComputerScience/quantum-algorithms/shor-s-order-finding-algorithm/fourier-transforms-block-encodings-and-error-budgets/block-encodings-and-their-products/is-block-encoding.md)

## Proof depends on

- [Block encoding](../../../ComputerScience/quantum-algorithms/shor-s-order-finding-algorithm/fourier-transforms-block-encodings-and-error-budgets/block-encodings-and-their-products/is-block-encoding.md)

## Sources

- A. M. Childs and N. Wiebe, *Hamiltonian simulation using linear combinations of unitary operations*, Quantum Inf. Comput. 12 (2012), 901–924, Section 2. <https://doi.org/10.26421/QIC12.11-12-1>
- D. W. Berry, A. M. Childs, R. Cleve, R. Kothari and R. D. Somma, *Simulating Hamiltonian dynamics with a truncated Taylor series*, Phys. Rev. Lett. 114 (2015), 090502, equations (1)–(4). <https://doi.org/10.1103/PhysRevLett.114.090502>
- A. Gilyén, Y. Su, G. H. Low and N. Wiebe, *Quantum singular value transformation and beyond: exponential improvements for quantum matrix arithmetics*, Proc. 51st Annual ACM STOC (2019), 193–204 (full version arXiv:1806.01838v1, Definition 51). <https://doi.org/10.1145/3313276.3316366>

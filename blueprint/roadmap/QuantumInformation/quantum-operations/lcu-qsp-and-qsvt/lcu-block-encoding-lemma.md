# Linear combination of block-encodings lemma

Given a $(\beta, b, \varepsilon_1)$-state-preparation pair $(P_L, P_R)$ for coefficients $y_0, \dots, y_{m-1} \in \mathbb{C}$ and $(\alpha, a, \varepsilon_2)$-block-encodings $U_j$ of operators $A_j$, the unitary $W = (P_L^\dagger \otimes I)\,\mathrm{SELECT}(U_j)\,(P_R \otimes I)$ is an $(\alpha\beta, a + b, \alpha\varepsilon_1 + \beta\varepsilon_2)$-block-encoding of $A = \sum_j y_j A_j$.

Let $\mathcal{H}$ be a finite-dimensional complex Hilbert space, let $m \ge 1$ and $b = \lceil \log_2 m \rceil$, let $y = (y_0, \dots, y_{m-1}) \in \mathbb{C}^m$, and let $\alpha, \beta > 0$ and $\varepsilon_1, \varepsilon_2 \ge 0$. Suppose:
- $(P_L, P_R)$ is a *$(\beta, b, \varepsilon_1)$-state-preparation pair* for $y$ (meaning $P_L, P_R \in U((\mathbb{C}^2)^{\otimes b})$ satisfy $\|y\|_1 = \sum_{j=0}^{m-1} |y_j| \le \beta$, $\sum_{j=0}^{m-1} |y_j - \beta c_j^* d_j| \le \varepsilon_1$ and $c_j^* d_j = 0$ for $j \ge m$, where $P_L|0^b\rangle = \sum_j c_j |j\rangle$ and $P_R|0^b\rangle = \sum_j d_j |j\rangle$);
- for each $0 \le j < m$, $U_j$ is an $(\alpha, a, \varepsilon_2)$-block-encoding of an operator $A_j \in \mathcal{L}(\mathcal{H})$ (meaning $\|A_j - \alpha \tilde{A}_j\| \le \varepsilon_2$ where $\tilde{A}_j = (\langle 0^a| \otimes I) U_j (|0^a\rangle \otimes I)$ satisfies $\|\tilde{A}_j\| \le 1$).

(Gilyén–Su–Low–Wiebe 2019, full version arXiv:1806.01838v1, Lemma 52) Define $\mathrm{SELECT} = \sum_{j=0}^{m-1} |j\rangle\langle j| \otimes U_j + \sum_{j=m}^{2^b-1} |j\rangle\langle j| \otimes I$ and $W = (P_L^\dagger \otimes I_a \otimes I_{\mathcal{H}})\,\mathrm{SELECT}\,(P_R \otimes I_a \otimes I_{\mathcal{H}})$. Then $W$ is an $(\alpha\beta, a + b, \alpha\varepsilon_1 + \beta\varepsilon_2)$-block-encoding of $A = \sum_{j=0}^{m-1} y_j A_j$:

$$
\Bigl\|A - \alpha\beta\bigl(\langle 0^{a+b}| \otimes I_{\mathcal{H}}\bigr)\, W\, \bigl(|0^{a+b}\rangle \otimes I_{\mathcal{H}}\bigr)\Bigr\| \le \alpha\,\varepsilon_1 + \beta\,\varepsilon_2.
$$

Gilyén–Su–Low–Wiebe state the error as $\alpha\varepsilon_1 + \alpha\beta\varepsilon_2$, which the bound above implies when $\alpha \ge 1$; the bound $\alpha\varepsilon_1 + \beta\varepsilon_2$ is the one the proof sketch below gives.

In the exact case ($\varepsilon_1 = \varepsilon_2 = 0$, $U_j$ unitary with $\alpha = 1$, $a = 0$, $y_j > 0$), this recovers the exact $(\sum_j y_j, b, 0)$-block-encoding of $\sum_j y_j U_j$.

## Proof sketch

Direct matrix evaluation gives $(\langle 0^{a+b}| \otimes I) W (|0^{a+b}\rangle \otimes I) = \sum_{j=0}^{m-1} c_j^* d_j \tilde{A}_j$. By the triangle inequality,

$$
\left\|\sum_j y_j A_j - \alpha\beta \sum_j c_j^* d_j \tilde{A}_j\right\| \le \sum_j |y_j - \beta c_j^* d_j|\,\|\alpha \tilde{A}_j\| + \sum_j |y_j|\,\|A_j - \alpha \tilde{A}_j\|.
$$

Because $\|\tilde{A}_j\| \le 1$ (hence $\|\alpha \tilde{A}_j\| \le \alpha$) and $\sum_j |y_j| \le \beta$, the first sum is at most $\alpha \varepsilon_1$ and the second is at most $\beta \varepsilon_2$, yielding $\alpha \varepsilon_1 + \beta \varepsilon_2$.

## Depends on

- [Linear combination of unitaries (LCU): PREPARE and SELECT oracles](linear-combination-of-unitaries-prepare-select.md)
- [Block encoding](../../../ComputerScience/quantum-algorithms/shor-s-order-finding-algorithm/fourier-transforms-block-encodings-and-error-budgets/block-encodings-and-their-products/is-block-encoding.md)

## Proof depends on

- [Linear combination of unitaries (LCU): PREPARE and SELECT oracles](linear-combination-of-unitaries-prepare-select.md)
- [Product of block-encodings under a norm bound](../../../ComputerScience/quantum-algorithms/shor-s-order-finding-algorithm/fourier-transforms-block-encodings-and-error-budgets/block-encodings-and-their-products/mul-of-norm-le.md)

## Sources

- A. Gilyén, Y. Su, G. H. Low and N. Wiebe, *Quantum singular value transformation and beyond: exponential improvements for quantum matrix arithmetics*, Proc. 51st Annual ACM STOC (2019), 193–204 (full version arXiv:1806.01838v1, Lemma 52). <https://doi.org/10.1145/3313276.3316366>

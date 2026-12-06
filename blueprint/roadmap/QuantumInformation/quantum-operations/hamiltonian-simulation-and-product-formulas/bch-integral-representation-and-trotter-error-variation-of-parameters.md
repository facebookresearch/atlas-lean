# Variation-of-parameters representation for product-formula error

For any $C^1$ unitary product formula $S(t)$ satisfying $S(0) = I$ approximating $e^{-itH}$ on a finite-dimensional Hilbert space, the additive error satisfies the exact variation-of-parameters identity $S(t) - e^{-itH} = \int_0^t e^{-i(t-s)H} \bigl(S'(s) + i H S(s)\bigr)\,ds$, which expresses Trotter error exclusively through nested commutators of the Hamiltonian summands.

Let $H$ be a Hermitian operator on a finite-dimensional complex Hilbert space $\mathcal{H}$, and let $S : \mathbb{R} \to \mathcal{L}(\mathcal{H})$ be a continuously differentiable family of operators with $S(0) = I$. Define the *additive error* $E(t) = S(t) - e^{-itH}$ and the *residual generator defect* $R(s) = S'(s) + i H S(s)$.

**(1)** (Duhamel / variation-of-parameters identity) For every $t \in \mathbb{R}$,

$$
S(t) - e^{-itH} = \int_0^t e^{-i(t - s)H} \bigl(S'(s) + i H S(s)\bigr)\,ds,
$$

and therefore, since $e^{-i(t-s)H}$ is unitary,

$$
\bigl\|S(t) - e^{-itH}\bigr\| \le \int_0^{|t|} \bigl\|S'(\operatorname{sgn}(t)\,u) + i H S(\operatorname{sgn}(t)\,u)\bigr\|\,du.
$$

**(2)** (Subadditive $r$-step accumulation) If $S(t)$ is unitary for all $t \in \mathbb{R}$ and $r \ge 1$ is an integer, then

$$
\bigl\|S(t/r)^r - e^{-itH}\bigr\| \le r\,\bigl\|S(t/r) - e^{-i(t/r)H}\bigr\|.
$$

**(3)** (Nested-commutator expansion) For a product of exponentials $S(t) = \prod_{j=1}^{J}{}^{\leftarrow} e^{-i t a_j H_{\gamma_j}}$ of order $p \ge 1$, repeatedly applying $e^{X} Y e^{-X} = Y + \int_0^1 e^{uX} [X, Y] e^{-uX}\,du$ to $S'(s) S(s)^{-1} + i H$ cancels all terms of order $0, 1, \dots, p-1$ and expresses $S'(s) + i H S(s)$ as a linear combination of unitary-conjugated $(p+1)$-fold nested commutators multiplied by $s^p$.

## Proof sketch

Differentiate $f(s) = e^{isH} S(s)$ on $[0, t]$: $f'(s) = e^{isH}(S'(s) + i H S(s))$ and $f(0) = I$. Integrating from $0$ to $t$ and multiplying on the left by $e^{-itH}$ gives Part 1. Part 2 follows by telescoping $A^r - B^r = \sum_{j=0}^{r-1} A^j (A - B) B^{r-1-j}$ with unitary $A = S(t/r)$ and $B = e^{-i(t/r)H}$. Part 3 follows by differentiating each factor of $S(s)$, pulling the resulting $-i a_j H_{\gamma_j}$ past the preceding exponentials using the integral Hadamard formula, and enforcing the $p$-th order condition.

## Depends on

- [Higher-order Suzuki fractal product formulas](suzuki-fractal-product-formulas.md)
- [Time evolution by a Hermitian Hamiltonian is unitary](../../../Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/unitary-time-evolution.md)

## Proof depends on

- [Time evolution by a Hermitian Hamiltonian is unitary](../../../Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/unitary-time-evolution.md)
- [Error bound for the r-step Lie–Trotter product](../../../Analysis/operator-algebras/exponential-limits-and-the-lie-trotter-formula/lie-trotter-error-bounds/norm-trotter-step-pow-sub-exp-le.md)

## Sources

- A. M. Childs, Y. Su, M. C. Tran, N. Wiebe and S. Zhu, *Theory of Trotter error with commutator scaling*, Phys. Rev. X 11 (2021), 011020, Section III, Theorem 3 and Lemma 4. <https://doi.org/10.1103/PhysRevX.11.011020>

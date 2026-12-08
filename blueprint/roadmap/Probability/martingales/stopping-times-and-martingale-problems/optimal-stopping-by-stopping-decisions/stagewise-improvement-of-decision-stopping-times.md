# Stage-wise improvement of stopping times built from decisions

In the setting of [stopping times built from stopping decisions](decision-stopping-times.md), let
$n \in \{0, 1, \dots, N - 1\}$ and let

$$
\tau_{n+1} = \sum_{m=n+1}^{N} m\,f_m(X_m)\prod_{j=n+1}^{m-1}\bigl(1 - f_j(X_j)\bigr) \in \mathcal T_{n+1}
$$

for measurable $f_{n+1}, \dots, f_N : \mathbb{R}^d \to \{0, 1\}$ with $f_N \equiv 1$. Then there is a measurable
$f_n : \mathbb{R}^d \to \{0, 1\}$ such that the stopping time
$\tau_n = \sum_{m=n}^{N} m\,f_m(X_m)\prod_{j=n}^{m-1}(1 - f_j(X_j))$ $\in \mathcal T_n$ satisfies

$$
E\,g(\tau_n, X_{\tau_n}) \ge V_n - \bigl(V_{n+1} - E\,g(\tau_{n+1}, X_{\tau_{n+1}})\bigr) .
$$

One such choice is $f_n(x) = 1$ if $g(n, x) \ge h_n(x)$ and $f_n(x) = 0$ otherwise, where $h_n$ is measurable with $h_n(X_n)$
a version of $E[g(\tau_{n+1}, X_{\tau_{n+1}}) \mid X_n]$.

## Depends on

- [Stopping times built from stopping decisions](decision-stopping-times.md)
- [Conditional expectation given a σ-field](../../../foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

- [Conditioning a function of the future on the present](conditioning-a-function-of-the-future-on-the-present.md)
- [Doob–Dynkin lemma](../../../../MeasureTheory/measurable-spaces/factorization-of-measurable-functions/exists-eq-measurable-comp.md)
- [Conditional expectation](../../../foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [The conditional expectation has the integrals of the function over the conditioning σ-field](../../../foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/set-integral-cond-exp.md)

Put $G = g(\tau_{n+1}, X_{\tau_{n+1}})$. Since $\tau_{n+1}$ is determined by $X_{n+1}, \dots, X_N$, $G = \Phi(X_{n+1}, \dots, X_N)$ for a measurable $\Phi$, and $G$ is integrable because $|G| \le \sum_{m=n+1}^{N}|g(m, X_m)|$. Its conditional expectation given $\sigma(X_n)$ has a $\sigma(X_n)$-measurable real version; as $\mathbb{R}$ is a nonempty standard Borel space and $\sigma(X_n)$ is the $\sigma$-algebra pulled back along $X_n$, the Doob–Dynkin lemma gives a measurable $h_n$ with that version equal to $h_n(X_n)$, and by [conditioning a function of the future on the present](conditioning-a-function-of-the-future-on-the-present.md) (applied to $\Phi$), $h_n(X_n)$ is also a version of $E[G \mid \mathcal F_n]$. Hence $E[G\mathbf 1_B] = E[h_n(X_n)\mathbf 1_B]$ for every $B \in \mathcal F_n$.

Let $f_n = \mathbf 1_{\{g(n, \cdot) \ge h_n\}}$, measurable, and $A = \{f_n(X_n) = 1\} \in \mathcal F_n$. Then $\tau_n = n$ on $A$ and $\tau_n = \tau_{n+1}$ off $A$, so
$E\,g(\tau_n, X_{\tau_n})$ $= E[g(n, X_n)\mathbf 1_A] + E[h_n(X_n)\mathbf 1_{A^c}]$ $= E\max(g(n, X_n), h_n(X_n))$ $= E\,G + E\bigl(g(n, X_n) - h_n(X_n)\bigr)^{+}$.

Let $\tau \in \mathcal T_n$ and $\tilde\tau$ $= \tau_{n+1}\mathbf 1_{\{\tau = n\}} + \tau\mathbf 1_{\{\tau \ne n\}}$. For $m \ge n + 1$, $\{\tilde\tau = m\}$ $= (\{\tau = n\} \cap \{\tau_{n+1} = m\}) \cup \{\tau = m\}$ $\in \mathcal F_m$, so $\tilde\tau \in \mathcal T_{n+1}$ and $E\,g(\tilde\tau, X_{\tilde\tau}) \le V_{n+1}$. Since $g(\tilde\tau, X_{\tilde\tau}) = G$ on $\{\tau = n\}$ and $g(\tau, X_\tau)$ elsewhere, and $\{\tau = n\} \in \mathcal F_n$,

$$
E\,g(\tau, X_\tau) = E[g(n, X_n)\mathbf 1_{\{\tau = n\}}] - E[h_n(X_n)\mathbf 1_{\{\tau = n\}}] + E\,g(\tilde\tau, X_{\tilde\tau}) \le E\bigl(g(n, X_n) - h_n(X_n)\bigr)^{+} + V_{n+1} = E\,g(\tau_n, X_{\tau_n}) - E\,G + V_{n+1}.
$$

Taking the supremum over $\tau \in \mathcal T_n$ gives

$$
V_n \le E\,g(\tau_n, X_{\tau_n}) + V_{n+1} - E\,g(\tau_{n+1}, X_{\tau_{n+1}}).
$$

## Sources

- S. Becker, P. Cheridito and A. Jentzen, "Deep optimal stopping", *Journal of Machine Learning Research* 20(74):1–25, 2019, <https://jmlr.org/papers/v20/18-232.html>, Theorem 1 and its proof (the Doob–Dynkin lemma gives $h_n$; they deduce from the Markov property that $h_n(X_n)$ is also a version of the conditional expectation given $\mathcal F_n$, which here follows from the linked lemma; the comparison with an arbitrary $\tau \in \mathcal T_n$ uses $\tilde\tau$ $= \tau_{n+1}\mathbb 1_{\{\tau = n\}} + \tau\mathbb 1_{\{\tau \ne n\}}$ $\in \mathcal T_{n+1}$).

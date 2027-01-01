# Lagged transfer entropy and entropy upper bounds

For a finite joint law of a target's next value, its length-$k$ history and a source's length-$\ell$ history, with lag lengths $k, \ell \ge 1$ (possibly different), the lag-$(k, \ell)$ transfer entropy $\mathrm{TE}_{J \to I}^{(k, \ell)}$ (in bits) is a conditional mutual information, equals transfer entropy when $k = \ell$, is monotone in the source lag $\ell$, and is bounded above by $H(I_{n+1} \mid I_n^{(k)}) \le \log_2 |\mathcal{A}|$.

## Statement

Let $\mathcal{A}$ and $\mathcal{B}$ be finite alphabets with $\mathcal{A}$ nonempty, and fix history lengths $k, \ell \ge 1$. Let $P$ be any probability distribution on $\mathcal{A} \times \mathcal{A}^k \times \mathcal{B}^\ell$, the joint law of $(I_{n+1}, I_n^{(k)}, J_n^{(\ell)})$, where $I_n^{(k)} = (I_n, \dots, I_{n-k+1})$ and $J_n^{(\ell)} = (J_n, \dots, J_{n-\ell+1})$ list the histories newest first; no stationarity is assumed. Measuring logarithms in base $2$ (bits), define the **lag-$(k, \ell)$ transfer entropy** from $J$ to $I$ by

$$
\mathrm{TE}_{J \to I}^{(k, \ell)} = \sum_{x, u, v} P(x, u, v) \log_2 \frac{P(x \mid u, v)}{P(x \mid u)},
$$

summed over triples $(x, u, v)$ in $\mathcal{A} \times \mathcal{A}^k \times \mathcal{B}^\ell$ with $P(x, u, v) > 0$. The equal-lag case is [Transfer entropy is conditional mutual information](../../../Biology/mathematical-neuroscience/neural-coding/neural-data-analysis-and-model-fitting/transfer-entropy-connectivity-inference/transfer-entropy-eq-cmi.md). For arbitrary history lengths:

1. (**Conditional mutual information.**) $\mathrm{TE}_{J \to I}^{(k, \ell)} = I\bigl(I_{n+1};\, J_n^{(\ell)} \mid I_n^{(k)}\bigr)$.

2. (**Equal lags.**) For $k = \ell$, the lag-$(k, k)$ transfer entropy of any such law equals its [transfer entropy](../../../Biology/mathematical-neuroscience/neural-coding/neural-data-analysis-and-model-fitting/transfer-entropy-connectivity-inference/transfer-entropy.md).

3. (**Monotonicity in the source lag.**) For every $\ell'$ with $1 \le \ell' \le \ell$, the lag-$(k, \ell')$ transfer entropy of the law of $(I_{n+1}, I_n^{(k)}, J_n^{(\ell')})$ is at most $\mathrm{TE}_{J \to I}^{(k, \ell)}$.

4. (**Entropy upper bound.**)

    $$
    \mathrm{TE}_{J \to I}^{(k, \ell)} \le H\bigl(I_{n+1} \mid I_n^{(k)}\bigr) \le \log_2 |\mathcal{A}|.
    $$

## Expansion

Statement prerequisites:

- [Transfer entropy](../../../Biology/mathematical-neuroscience/neural-coding/neural-data-analysis-and-model-fitting/transfer-entropy-connectivity-inference/transfer-entropy.md)
- [Conditional mutual information of a finite joint law](../../../InformationTheory/entropy-and-mutual-information/conditional-mutual-information/finite-conditional-mutual-information.md)

Proof prerequisites:

- [Conditional mutual information of a finite joint law](../../../InformationTheory/entropy-and-mutual-information/conditional-mutual-information/finite-conditional-mutual-information.md)

## Sources

- T. Schreiber, ["Measuring information transfer"](https://doi.org/10.1103/PhysRevLett.85.461), *Physical Review Letters* 85 (2000), no. 2, 461–464, Equation (4).
- T. Bossomaier, L. Barnett, M. Harré, and J. T. Lizier, [*An Introduction to Transfer Entropy*](https://doi.org/10.1007/978-3-319-43222-9), Springer, 2016, Chapter 4.

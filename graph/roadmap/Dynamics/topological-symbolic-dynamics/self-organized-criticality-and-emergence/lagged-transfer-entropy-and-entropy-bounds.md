# Lagged transfer entropy and entropy upper bounds

For jointly stationary finite-alphabet processes $(I_n)$ and $(J_n)$ with lag lengths $k, \ell \ge 1$ (possibly different), the lag-$(k, \ell)$ transfer entropy $\mathrm{TE}_{J \to I}^{(k, \ell)}$ (in bits) generalizes equal-lag transfer entropy and is monotone in the source lag $\ell$ and bounded above by $H(I_{n+1} \mid I_n^{(k)}) \le \log_2 |\mathcal{A}|$.

## Statement

Let $(I_n)_{n \in \mathbb{Z}}$ and $(J_n)_{n \in \mathbb{Z}}$ be jointly stationary stochastic processes taking values in finite nonempty alphabets $\mathcal{A}$ and $\mathcal{B}$, and fix arbitrary history lengths $k, \ell \ge 1$. Write $I_n^{(k)} = (I_n, \dots, I_{n-k+1})$ and $J_n^{(\ell)} = (J_n, \dots, J_{n-\ell+1})$. Measuring logarithms in base $2$ (bits), define the **lag-$(k, \ell)$ transfer entropy** from $J$ to $I$ by

$$
\mathrm{TE}_{J \to I}^{(k, \ell)} = \sum_{x, u, v} P(x, u, v) \log_2 \frac{P(x \mid u, v)}{P(x \mid u)},
$$

summed over triples $(x, u, v)$ in $\mathcal{A} \times \mathcal{A}^k \times \mathcal{B}^\ell$ with $P(x, u, v) > 0$. Extending the equal-lag conditional-mutual-information representation of [transfer entropy](../../../Biology/mathematical-neuroscience/neural-coding-information-and-decisions/neural-coding/neural-data-analysis-and-model-fitting/transfer-entropy-connectivity-inference/transfer-entropy.md):

1. (**Conditional mutual information and lag monotonicity.**) For all $k, \ell \ge 1$,

    $$
    \mathrm{TE}_{J \to I}^{(k, \ell)} = I\bigl(I_{n+1};\, J_n^{(\ell)} \mid I_n^{(k)}\bigr) \le \mathrm{TE}_{J \to I}^{(k, \ell + 1)},
    $$

    so extending the source history $\ell$ never decreases transfer entropy (whereas increasing the target history $k$ can either increase or decrease it).

2. (**Sharp entropy upper bound.**) For all $k, \ell \ge 1$,

    $$
    0 \le \mathrm{TE}_{J \to I}^{(k, \ell)} \le H\bigl(I_{n+1} \mid I_n^{(k)}\bigr) \le \log_2 |\mathcal{A}|,
    $$

    with equality $\mathrm{TE}_{J \to I}^{(k, \ell)} = H(I_{n+1} \mid I_n^{(k)})$ if and only if $I_{n+1}$ is almost surely a deterministic function of $(I_n^{(k)}, J_n^{(\ell)})$.

## Proof idea

Bayes's rule identifies $\mathrm{TE}_{J \to I}^{(k, \ell)}$ with $I(I_{n+1}; J_n^{(\ell)} \mid I_n^{(k)})$, equal to

$$
H\bigl(I_{n+1} \mid I_n^{(k)}\bigr) - H\bigl(I_{n+1} \mid I_n^{(k)}, J_n^{(\ell)}\bigr).
$$

Conditioning on the additional variable $J_{n-\ell}$ cannot increase the second term, giving monotonicity in $\ell$. Nonnegativity of discrete conditional entropy gives $H(I_{n+1} \mid I_n^{(k)}, J_n^{(\ell)}) \ge 0$ (with equality iff $I_{n+1}$ is a.s. determined by $(I_n^{(k)}, J_n^{(\ell)})$), while $H(I_{n+1} \mid I_n^{(k)}) \le H(I_{n+1}) \le \log_2 |\mathcal{A}|$.

## Depends on

- [Transfer entropy](../../../Biology/mathematical-neuroscience/neural-coding-information-and-decisions/neural-coding/neural-data-analysis-and-model-fitting/transfer-entropy-connectivity-inference/transfer-entropy.md)
- [Conditional mutual information of a finite joint law](../../../InformationTheory/entropy-and-mutual-information/conditional-mutual-information/finite-conditional-mutual-information.md)

## Proof depends on

- [Transfer entropy](../../../Biology/mathematical-neuroscience/neural-coding-information-and-decisions/neural-coding/neural-data-analysis-and-model-fitting/transfer-entropy-connectivity-inference/transfer-entropy.md)
- [Conditional mutual information of a finite joint law](../../../InformationTheory/entropy-and-mutual-information/conditional-mutual-information/finite-conditional-mutual-information.md)

## Sources

- T. Schreiber, ["Measuring information transfer"](https://doi.org/10.1103/PhysRevLett.85.461), *Physical Review Letters* 85 (2000), no. 2, 461–464, Equation (4).
- T. Bossomaier, L. Barnett, M. Harré, and J. T. Lizier, [*An Introduction to Transfer Entropy*](https://doi.org/10.1007/978-3-319-43222-9), Springer, 2016, Chapter 4.

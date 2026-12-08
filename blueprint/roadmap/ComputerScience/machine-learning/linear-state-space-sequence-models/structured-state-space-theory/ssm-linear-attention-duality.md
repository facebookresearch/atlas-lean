# Structured state-space duality with masked linear attention

A scalar-identity selective state-space recurrence $h_t = a_t h_{t-1} + B_t x_t$, $y_t = C_t^\top h_t$ equals the semiseparable matrix product $y = (L \odot C B^\top) x$, unifying recurrent SSMs with causally masked linear attention.

Let $T \ge 1$ be the sequence length and $N \ge 1$ the state dimension. Consider a time-varying selective state-space recurrence with scalar state transition multipliers $a_1, \dots, a_T \in \mathbb{R}$, input projections $B_1, \dots, B_T \in \mathbb{R}^N$, output projections $C_1, \dots, C_T \in \mathbb{R}^N$, and scalar input sequence $x = (x_1, \dots, x_T)^\top \in \mathbb{R}^T$:

$$
h_0 = 0, \qquad h_t = a_t h_{t-1} + B_t x_t, \qquad y_t = C_t^\top h_t \qquad (t = 1, \dots, T).
$$

Define the $T \times T$ lower-triangular **1-semiseparable mask matrix** $L \in \mathbb{R}^{T \times T}$ by

$$
L_{t, s} = \begin{cases}
\displaystyle\prod_{r = s + 1}^{t} a_r, & \text{if } t \ge s, \\[8pt]
0, & \text{if } t < s,
\end{cases}
$$

(with empty product $L_{t, t} = 1$), and let $B, C \in \mathbb{R}^{T \times N}$ stack the rows $B_t^\top$ and $C_t^\top$.

Then the output vector $y = (y_1, \dots, y_T)^\top$ satisfies the exact duality identity (Dao and Gu, Theorem 3.5 and Corollary 5.1)

$$
y = M x, \qquad M = L \odot (C B^\top),
$$

where $\odot$ denotes the entrywise Hadamard product. In particular:

1. **Recurrent form.** Evaluating $y$ via the state recursion costs $O(T N)$ time and $O(N)$ memory per step.
2. **Quadratic / attention form.** Identifying queries $Q = C$, keys $K = B$, and values $V = x$, $M x = (L \odot Q K^\top) V$ is identically causally masked linear self-attention with data-dependent mask $L$ (a decay mask when $0 \le a_t \le 1$) (recovering standard undecayed causal linear attention when $a_t \equiv 1$).

## Depends on

- [A state-space layer with fixed parameters is a semiseparable matrix](../ssm-matrix-form.md)

## Proof depends on

- [A state-space layer with fixed parameters is a semiseparable matrix](../ssm-matrix-form.md)

## Background

- [Time-invariant state-space layers are lower-triangular Toeplitz matrices](../lti-ssm-eq-lower-toeplitz.md): time-invariant special case reducing to lower-Toeplitz convolution

## Sources

- T. Dao and A. Gu, *Transformers are SSMs: generalized models and efficient algorithms through structured state space duality*, Proceedings of the 41st International Conference on Machine Learning (ICML 2024), PMLR 235, 10041–10071, Theorem 3.5, Section 5.1, and Corollary 5.1. <https://proceedings.mlr.press/v235/dao24a.html>

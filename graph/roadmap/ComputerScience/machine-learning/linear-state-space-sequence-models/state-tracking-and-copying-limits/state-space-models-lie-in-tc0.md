# State-space models lie in uniform TC0 and cannot track state unless TC0 = NC1

Log-precision linear state-space layers with zero initial state, evaluated in convolutional form and either time invariant, with parameters and matrix powers computable in uniform TC0, or diagonal with input-dependent entries computable in uniform TC0, can be simulated by uniform TC0 circuits, so they share the state-tracking limits of transformers unless TC0 equals NC1.

**Theorem (state-space models lie in uniform $\mathsf{TC}^0$).** Consider a generalized linear state-space layer with state $h_i \in \mathbb{R}^d$, input $x_i$ and output $y_i$,

$$
h_i = \bar A_i h_{i-1} + \bar B_i x_i, \qquad y_i = C_i h_i + D_i x_i ,
$$

in the log-precision floating-point model, where all numbers are floats with $c \log n$ bits for a fixed constant $c$ and inputs of length $n$. Assume one of the following.

1. (Non-gated layer.) $\bar A_i = \bar A$, $\bar B_i = \bar B$, $C_i = C$ and $D_i = D$ for all $i$.
2. (Diagonal layer.) Each $\bar A_i = \operatorname{diag}(\bar a_i)$ is diagonal, and each of $\bar a_i, \bar B_i, C_i, D_i$ is computable from $x_i$ by a log-space-uniform $\mathsf{TC}^0$ circuit family.

Let $h_0 = 0$. In case 1 let the parameters $\bar A, \bar B, C, D$ for length $n$ be computable from $1^n$ by a log-space-uniform $\mathsf{TC}^0$ circuit family, and let the powers $\bar A^k$, $k \le n$, be computable in uniform $\mathsf{TC}^0$ in this number format (the supported powering regime); without uniformity $D$ could encode arbitrary bits depending on $n$. Then there is a log-space-uniform $\mathsf{TC}^0$ circuit family computing the layer's outputs in convolutional form,

$$
y_i = \sum_{j \le i} C_i \bar A_i \cdots \bar A_{j+1} \bar B_j x_j + D_i x_i ,
$$

where the sum is accumulated before it is rounded to log precision. These outputs can differ from those of the recurrence evaluated step by step in floating point: for $\bar A = \bar B = C = 1$ and $D = 0$, a running sum of a large float, $1$ and the negative of the large float can lose the $1$. Hence a network with a constant number of such layers, evaluated in this form, interleaved with pointwise projections, nonlinearities and normalizations that are themselves computed in log precision by log-space-uniform $\mathsf{TC}^0$ circuits, is computed by log-space-uniform $\mathsf{TC}^0$ circuits of polynomial size.

As a conditional corollary, if $\mathsf{TC}^0 \ne \mathsf{NC}^1$ then no such network solves an $\mathsf{NC}^1$-complete problem, such as the word problem of the symmetric group $S_5$. The diagonality in item 2 matters: input-dependent permutation matrices $\bar A_i$ would let the products $\bar A_n \cdots \bar A_1$ track $S_5$ words.

## Expansion

For $h_0 = 0$ the layer's convolutional form writes each output as the direct term $D_i x_i$ plus a sum over $j \le i$ of products $C_i \bar A_i \cdots \bar A_{j+1} \bar B_j x_j$. The parameters are uniformly available, so it suffices that iterated addition, iterated products of floats and matrix powering are in uniform $\mathsf{TC}^0$ for log-precision floats; in case 1 the products are powers $\bar A^{i-j}$, and in case 2 they are coordinatewise iterated products of scalars. The simulation of the remaining operations follows the known simulations for log-precision transformers. Pages needed: the log-precision floating-point model, iterated addition and product of floats in uniform $\mathsf{TC}^0$, matrix powering in uniform $\mathsf{TC}^0$, the convolutional form of a linear state-space layer, and the $\mathsf{NC}^1$-completeness of the $S_5$ word problem.

## Depends on

- [A state-space layer with fixed parameters is a semiseparable matrix](../ssm-matrix-form.md)

## Proof depends on

- [A state-space layer with fixed parameters is a semiseparable matrix](../ssm-matrix-form.md)

## Sources

- W. Merrill, J. Petty and A. Sabharwal, *The illusion of state in state-space models*, Proceedings of the 41st International Conference on Machine Learning (ICML 2024), PMLR 235, 35492-35506, 2024; numbering of arXiv:2404.08819v3, Theorems 4.2 and 4.4. <https://arxiv.org/abs/2404.08819v3>

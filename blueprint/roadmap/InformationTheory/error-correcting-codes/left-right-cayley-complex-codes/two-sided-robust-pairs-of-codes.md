# Two-sided robust pairs of codes

This page defines two-sided robustness of a pair of linear codes of the same length. The notion is a condition both on the tensor code of the pair and on the tensor code of the pair of dual codes.

Let $C_1, C_2 \subseteq \mathbb{F}_2^{n}$ be linear codes of the same length $n$, and view words of length $n^2$ as $n \times n$ matrices, so that $C_1 \otimes C_2$ consists of the matrices whose columns lie in $C_1$ and whose rows lie in $C_2$. The dual of a linear code $C \subseteq \mathbb{F}_2^{n}$ is $C^{\perp} = \{ y \in \mathbb{F}_2^{n} : \sum_{k=1}^{n} x_k y_k = 0 \text{ for all } x \in C \}$. So $C_1^{\perp} \otimes C_2^{\perp}$ consists of the matrices whose columns lie in $C_1^{\perp}$ and whose rows lie in $C_2^{\perp}$.

For linear codes $D_1, D_2 \subseteq \mathbb{F}_2^{n}$ and $\kappa > 0$, the tensor code $D_1 \otimes D_2$ is $\kappa$-agreement testable when the following holds. For every matrix $c$ whose columns lie in $D_1$ and every matrix $r$ whose rows lie in $D_2$, there is $w \in D_1 \otimes D_2$ with $|c - r| \ge \kappa n \bigl( \#\{j : c_{\cdot j} \ne w_{\cdot j}\} + \#\{i : r_{i \cdot} \ne w_{i \cdot}\} \bigr)$. Here $c_{\cdot j}$ is the $j$-th column of $c$, $r_{i \cdot}$ is the $i$-th row of $r$, and $|\cdot|$ is Hamming weight, the number of nonzero entries. Let $\kappa > 0$.

**Definition.** Let $C_1 \otimes C_2$ be $\kappa$-agreement testable. The pair is **two-sided robust** if, in addition, the tensor product of the duals $C_1^{\perp} \otimes C_2^{\perp}$ is agreement testable, with the same parameter $\kappa$; the pair $(C_1, C_2)$ is then called $\kappa$-two-sided robust.

## Depends on

- [Agreement testability of tensor codes](agreement-testability-of-tensor-codes.md)

## Proof depends on

None.

## Sources

- I. Dinur, M.-H. Hsieh, T.-C. Lin, T. Vidick, "Good quantum LDPC codes with linear time decoders", STOC (2023), arXiv:2206.07750, Section 2.6, Definition of agreement testability and the corollary on robust code pairs and their duals.

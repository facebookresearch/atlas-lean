# Strict comparison of two concatenated unsigned blocks

Write $x=x_1\mathbin\|x_0$ and $y=y_1\mathbin\|y_0$ in binary, with the high block first. Corresponding blocks of $x$ and $y$ have the same width, and each block and concatenation is read as an unsigned integer. With $\mathbf 1$ denoting an indicator, $\oplus$ exclusive OR and $\wedge$ Boolean AND, the comparison satisfies

$$
\mathbf 1\{x<y\}=\mathbf 1\{x_1<y_1\}\oplus
  \bigl(\mathbf 1\{x_1=y_1\}\wedge\mathbf 1\{x_0<y_0\}\bigr).
$$

The accompanying equality test is $\mathbf 1\{x=y\}=\mathbf 1\{x_1=y_1\}\wedge\mathbf 1\{x_0=y_0\}$. The low blocks decide strict comparison only when the high blocks are equal.

## Depends on

None.

## Proof depends on

None.

## Sources

- Deevashwer Rathee et al., [CrypTFlow2: Practical 2-Party Secure Inference](https://doi.org/10.1145/3372297.3417274), ACM CCS 2020. [Author's version, p. 5, §3.1](https://arxiv.org/pdf/2010.06457v1#page=5): Equation (1) for strict comparison; Algorithm 1, step 16, and the equality invariant in “Correctness and security” for the equality test.

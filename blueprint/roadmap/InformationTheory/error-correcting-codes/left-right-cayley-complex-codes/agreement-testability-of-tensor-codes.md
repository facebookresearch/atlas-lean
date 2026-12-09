# Agreement testability of tensor codes

This page defines agreement testability of a tensor code of two linear codes. It takes a matrix with columns in one code and a matrix with rows in the other. It then asks how well their disagreement bounds the number of columns and rows that must change to reach one common codeword.

Let $C_1 \subseteq \mathbb{F}_2^{n_1}$ and $C_2 \subseteq \mathbb{F}_2^{n_2}$ be linear codes, and view words of length $n_1 n_2$ as $n_1 \times n_2$ matrices, so that $C_1 \otimes C_2$ consists of the matrices whose columns lie in $C_1$ and whose rows lie in $C_2$. For a matrix $c$, $c_{\cdot j}$ denotes its $j$-th column and $c_{i \cdot}$ its $i$-th row. For two matrices $c$ and $r$, $c - r$ is their entrywise difference. The Hamming weight $|\cdot|$ is the number of nonzero entries. Let $\kappa > 0$.

**Definition.** The tensor code $C_1 \otimes C_2$ is **$\kappa$-agreement testable** if for every matrix $c$ whose columns lie in $C_1$ and every matrix $r$ whose rows lie in $C_2$ there is $w \in C_1 \otimes C_2$ with

$$
\kappa \left( \frac{\#\{j : c_{\cdot j} \ne w_{\cdot j}\}}{n_2} + \frac{\#\{i : r_{i \cdot} \ne w_{i \cdot}\}}{n_1} \right) \le \frac{|c - r|}{n_1 n_2}.
$$

The left side counts the columns of $c$ and the rows of $r$ that must be changed, as fractions of the $n_2$ columns and the $n_1$ rows. Multiplied by $n_1 n_2$, it weights each changed column by its length $n_1$ and each changed row by its length $n_2$. When $n_1 = n_2 = n$, the condition reads $|c - r| \ge \kappa n \bigl( \#\{j : c_{\cdot j} \ne w_{\cdot j}\} + \#\{i : r_{i \cdot} \ne w_{i \cdot}\} \bigr)$, which is the second source's $d'_2$-agreement testability with $d'_2 = \kappa n$.

The displayed formula of the first source's Definition 2.8 counts the rows of the word whose columns lie in $C_1$ and the columns of the word whose rows lie in $C_2$. That is the reverse of the orientation the source gives in words. This page follows the orientation in words, which is also the orientation of the second source.

## Depends on

- [Minimum distance of a binary code](../locally-testable-codes/distance.md)

## Proof depends on

None.

## Sources

- I. Dinur, S. Evra, R. Livne, A. Lubotzky, S. Mozes, "Locally testable codes with constant rate, distance, and locality", STOC (2022), arXiv:2111.04808, Definition 2.8.
- I. Dinur, M.-H. Hsieh, T.-C. Lin, T. Vidick, "Good quantum LDPC codes with linear time decoders", STOC (2023), arXiv:2206.07750, Section 2.6, Definition of agreement testability.

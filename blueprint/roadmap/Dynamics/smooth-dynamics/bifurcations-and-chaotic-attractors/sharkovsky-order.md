# Sharkovsky order on the positive integers

The Sharkovsky order $\succ_S$ is a strict linear order on $\mathbb{Z}_{\ge 1}$ placing odd integers greater than $1$ first, followed by successive powers of $2$ times odd integers greater than $1$, and ending with the pure powers of $2$ in descending order.

## Definition

Write every positive integer $n \in \mathbb{Z}_{\ge 1}$ uniquely as $n = 2^k q$ with $k \in \mathbb{Z}_{\ge 0}$ and $q \ge 1$ odd. The **Sharkovsky strict total order** $\succ_S$ on $\mathbb{Z}_{\ge 1}$ is defined for $m = 2^a p$ and $n = 2^b q$ ($a, b \ge 0$, $p, q \ge 1$ odd) by declaring $m \succ_S n$ in exactly the following mutually exclusive cases:

1. $p > 1$ and $q = 1$ (every non-power of $2$ precedes every pure power of $2$).
2. $p > 1$, $q > 1$, and either $a < b$, or ($a = b$ and $p < q$).
3. $p = 1$, $q = 1$, and $a > b$ (powers of $2$ decrease: $\cdots \succ_S 8 \succ_S 4 \succ_S 2 \succ_S 1$).

Written out explicitly, the order begins and ends as

$$
3 \succ_S 5 \succ_S 7 \succ_S \cdots \succ_S 2 \cdot 3 \succ_S 2 \cdot 5 \succ_S \cdots \succ_S 2^2 \cdot 3 \succ_S \cdots \succ_S 2^3 \succ_S 2^2 \succ_S 2 \succ_S 1.
$$

Thus $3$ is the unique maximum element and $1$ is the unique minimum element of $(\mathbb{Z}_{\ge 1}, \succ_S)$. Write $m \succeq_S n$ when $m \succ_S n$ or $m = n$.

## Depends on

None. The definition uses only the unique $2$-adic factorization of positive integers.

## Proof depends on

None.

## Sources

- A. N. Sharkovskiĭ, "Coexistence of cycles of a continuous map of the line into itself", *Ukrainskiĭ Mat. Zh.* 16 (1964), no. 1, 61–71; English translation in [*International Journal of Bifurcation and Chaos* 5 (1995), 1263–1273](https://doi.org/10.1142/S0218127495000934).
- K. Burns and B. Hasselblatt, ["The Sharkovsky Theorem: A Natural Direct Proof"](https://doi.org/10.4169/amer.math.monthly.118.03.229), *American Mathematical Monthly* 118 (2011), no. 3, 229–244, Section 1.

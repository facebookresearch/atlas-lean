# Unit cost of a Cobb–Douglas technology

Let industry $i$ have a [Cobb–Douglas technology with Hicks-neutral productivity](cobb-douglas-technology-with-hicks-neutral-productivity.md), with exponents $\alpha_{ij}$ and productivities $A_i(S_i)$. Let $S_i \subseteq N$, and let $P \in \mathbb{R}^n$ with $P_j > 0$ for every $j \in S_i$.

**Theorem.** The unit cost of industry $i$ with suppliers $S_i$ at prices $P$, and wage $1$, is

$$K_i\bigl(S_i, A_i(S_i), P\bigr) = \min_{L_i, X_i \ge 0} \Bigl\{ L_i + \sum_{j \in S_i} P_j X_{ij} : F_i\bigl(S_i, A_i(S_i), L_i, X_i\bigr) = 1 \Bigr\} = \frac{1}{A_i(S_i)} \prod_{j \in S_i} P_j^{\alpha_{ij}}.$$

**Proof.** Write $\sigma = \sigma_i(S_i)$, $A = A_i(S_i)$ and

$$A' = \frac{A}{(1 - \sigma)^{1 - \sigma} \prod_{j \in S_i} \alpha_{ij}^{\alpha_{ij}}}.$$

Then $F_i(S_i, A, L_i, X_i)$ is the Cobb–Douglas function with productivity $A'$ of the inputs $L_i$ (exponent $1 - \sigma > 0$) and $X_{ij}$, $j \in S_i$ (exponents $\alpha_{ij} > 0$). These exponents sum to $1$, and the input prices are $1$ and $P_j > 0$.

By [the least cost of a Cobb–Douglas technology](../../../producer-theory/cobb-douglas-cost-function/is-least-cobb-douglas-cost.md), with output level $1$, the least cost of producing at least $1$ is

$$\frac{1}{A'} \Bigl(\frac{1}{1 - \sigma}\Bigr)^{1 - \sigma} \prod_{j \in S_i} \Bigl(\frac{P_j}{\alpha_{ij}}\Bigr)^{\alpha_{ij}} = \frac{1}{A} \prod_{j \in S_i} P_j^{\alpha_{ij}},$$

and this least cost is attained.

The minimum over $F_i = 1$ is the same.

- Every plan with $F_i = 1$ is a plan with $F_i \ge 1$.
- Conversely, a plan $(L_i, X_i)$ with $F_i(\cdot) = c \ge 1$ can be replaced by $(L_i, X_i)/c$, which has $F_i = 1$ by constant returns to scale and costs no more, because the prices are nonnegative.

So the least cost subject to $F_i = 1$ equals the least cost subject to $F_i \ge 1$, and it is attained. ∎

The source refers the proof of this formula to its Supplemental Material. This page derives it from the least-cost property of the Cobb–Douglas cost function.

## Depends on

- [Cobb–Douglas technology with Hicks-neutral productivity](cobb-douglas-technology-with-hicks-neutral-productivity.md)

## Proof depends on

- [The closed-form Cobb–Douglas cost is the least cost](../../../producer-theory/cobb-douglas-cost-function/is-least-cobb-douglas-cost.md)

## Sources

- D. Acemoglu and P. D. Azar, "Endogenous production networks", *Econometrica* 88(1):33–82, 2020, <https://doi.org/10.3982/ECTA15899>: Section 2.4, equation (8), p. 41.

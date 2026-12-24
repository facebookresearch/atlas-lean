# Hitting time from a specified starting time

Let $I$ be a preordered set of times equipped with a map $m$ from subsets of $I$ to $I$. Let $\Omega$ and $E$ be sets, $X_i : \Omega \to E$ a map for each $i \in I$, $B \subseteq E$ a target, and $s \in I$ the starting time. For $\omega \in \Omega$ put

$$H_s(\omega) = \{i \in I : s \le i,\ X_i(\omega) \in B\}.$$

The hitting time takes values in $I$ with a new greatest element $\infty$ adjoined. It is defined by

$$\tau_B^s(\omega) =
\begin{cases}
 m(H_s(\omega)) & \text{if } H_s(\omega) \ne \varnothing, \\
 \infty & \text{if } H_s(\omega) = \varnothing.
\end{cases}$$

Here $m$ denotes the operation used for set infima. The definition itself imposes no laws on $m$. For nonnegative real times with the usual infimum on nonempty sets, the search includes $s$ itself and uses $\infty$ for a path that never visits $B$ at or after $s$.

## Sources

- Mathlib, [`MeasureTheory.hittingAfter`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Process/HittingTime.lean#L42-L67).

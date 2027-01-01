# Rearrangement inequality

Let $R$ be a semiring with a linear order $\le$ in which, for all $a, b, c \in R$: $a \le b$ implies
$a + c \le b + c$; $a + b \le a + c$ implies $b \le c$; $a \le b$ gives some $d \in R$ with $b = a + d$; and $0 < a$
together with $b < c$ implies $ab < ac$ and $ba < ca$. Assume also $0 \le 1$ and $0 \ne 1$ (as in $\mathbb{N}$,
$\mathbb{Q}$ or $\mathbb{R}$). Take a finite set $\iota$ and maps $f, g : \iota \to R$ with $f(i) \le f(j)$ whenever
$g(i) < g(j)$. Then every permutation $\sigma$ of $\iota$ satisfies

$$
\sum_{i \in \iota} f(i)\, g\bigl(\sigma(i)\bigr) \le \sum_{i \in \iota} f(i)\, g(i).
$$

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, file
  Mathlib/Algebra/Order/Rearrangement.lean, lines 437–441.
  <https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Rearrangement.lean#L437-L441>

# Satisfies At update

Let $L$ be a first-order language, $C$ a type of cells and $M$ an $L$-structure. Let $\sigma$ be a computation, which assigns to every cell $y \in C$ at every time $j \in \mathbb{N}$ a term $\sigma_j(y)$ of $L$ with variables in $C$, and let $v_0 : C \to M$ give each cell its initial value. For every time $i \in \mathbb{N}$, cell $x \in C$ and term $t$ of $L$ with variables in $C$, the update atom $x \leftarrow t$ (assign the term $t$ to the cell $x$) holds at time $i$ of $\sigma$, interpreted in $M$ with initial values $v_0$, if and only if $\sigma_i(x) = t$, that is, the term that $\sigma$ assigns to $x$ at time $i$ is the term $t$ itself. The equality is syntactic equality of terms, not equality of their values in $M$.

## Remarks

The condition $\sigma_i(x) = t$ mentions neither $M$ nor $v_0$, so whether an update atom holds does not depend on the interpretation or on the initial values. The term $\sigma_i(x)$ is the right-hand side that $\sigma$ assigns to $x$ at time $i$, compared as written. Predicate atoms are interpreted instead: at time $i$ a predicate atom evaluates its argument terms at the cell values of time $i$, obtained from $v_0$ by applying the assignments of times $0, \dots, i-1$, so the assignment $\sigma_i$ first affects the cell values at time $i+1$.

## Sources

- B. Finkbeiner, P. Heim and N. Passing, *Temporal Stream Logic modulo Theories*, [arXiv:2104.14988v2](https://arxiv.org/abs/2104.14988v2), §3.1, p. 5, the update-atom clause: the term selected by the computation is compared syntactically.

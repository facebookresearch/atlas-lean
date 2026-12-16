# Every point of a finite set is periodic under an injective map of the set to itself

Let $A$ be a finite set, that is, a set in bijection with $\{0, 1, \dots, n - 1\}$ for some natural number $n$, and let $f \colon A \to A$ be injective. Then every $x \in A$ is a periodic point of $f$: there is a natural number $k > 0$ with $f^k(x) = x$, where $f^0$ is the identity and $f^{k+1} = f \circ f^k$. In the functional graph of $f$, which has an arc from each $y \in A$ to $f(y)$, this says that every vertex lies on a directed cycle, a loop when $f(x) = x$.

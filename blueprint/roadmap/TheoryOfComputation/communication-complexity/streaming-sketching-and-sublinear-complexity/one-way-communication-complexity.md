# One-way communication complexity

Let $X$ and $Y$ be sets, let $f : X \times Y \to \{0,1\}$, and let $\mathcal{D} \subseteq X \times Y$ be a promise domain. A deterministic protocol tree is *one way* if no node where Alice speaks lies below a node where Bob speaks, so Alice sends her bits first and Bob then computes the answer; its *one-way cost* is the largest number of Alice's bits on a root-to-leaf path. The *one-way deterministic complexity* $D^{\to}(f, \mathcal{D})$ is the least one-way cost of a one-way deterministic protocol whose output equals $f(x, y)$ for every $(x, y) \in \mathcal{D}$. If no such protocol exists, the value is $0$ by the convention $\inf \varnothing = 0$. The total-function case is $\mathcal{D} = X \times Y$.

## Sources

- E. Kushilevitz and N. Nisan, *Communication Complexity*, Cambridge University Press, 1997, Section 4.2, [https://doi.org/10.1017/CBO9780511574948](https://doi.org/10.1017/CBO9780511574948).

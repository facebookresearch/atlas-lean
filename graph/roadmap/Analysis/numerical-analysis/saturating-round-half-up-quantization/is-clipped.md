# Is Clipped

For a real step $\Delta$, integer limits $k_{\min}, k_{\max}$ and a real input $x$, let $r = \operatorname{round}(x / \Delta) = \lfloor x/\Delta + 1/2 \rfloor$ be the unclamped rounded code, with ties toward $+\infty$ and real division by zero equal to $0$. The input $x$ is clipped when $r < k_{\min}$ or $k_{\max} < r$. The tie rule matters at the top of the range: for $\Delta > 0$, the input $x = (k_{\max} + 1/2)\Delta$ has $r = k_{\max} + 1$ and is clipped.

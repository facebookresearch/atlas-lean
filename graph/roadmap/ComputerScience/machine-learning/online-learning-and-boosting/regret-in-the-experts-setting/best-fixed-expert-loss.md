# Best fixed-expert loss

For a finite nonempty set $X$ of experts, loss vectors $\ell_0, \ell_1, \ldots \in [0,1]^X$ and a horizon $t$, the *best fixed-expert loss* is the minimum over experts of their cumulative loss before round $t$, $L^t_{\min} = \min_{i \in X} \sum_{s < t} \ell_s(i)$. It is the loss of the best single expert, not the sum of the per-round minima; at $t = 0$ it is $0$.

## Sources

- Avrim Blum and Yishay Mansour, "Learning, Regret Minimization, and Equilibria", in N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), Algorithmic Game Theory, Cambridge University Press, 2007, Chapter 4.

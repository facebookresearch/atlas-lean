# Leaders before a round

For a finite nonempty set $X$ of experts, loss vectors $\ell_0, \ell_1, \ldots \in [0,1]^X$ and a round $t$, the *leaders* before round $t$ are the experts tied for the smallest cumulative loss strictly before round $t$, $S^t = \{ i \in X : \sum_{s<t} \ell_s(i) = L^t_{\min} \}$, where $L^t_{\min}$ is the [best fixed-expert loss](best-fixed-expert-loss.md).

## Related topics

- [Leaders nonempty](leaders-nonempty.md)

## Sources

- Avrim Blum and Yishay Mansour, "Learning, Regret Minimization, and Equilibria", in N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), Algorithmic Game Theory, Cambridge University Press, 2007, Chapter 4.

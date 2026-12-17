# Decision of an online algorithm in a round

Let $H$ be a [causal online algorithm](causal-online-experts-algorithm.md) on a finite nonempty set $X$ of experts, and let $\ell_0, \ell_1, \ldots \in [0,1]^X$ be a sequence of loss vectors. The *decision* of $H$ in round $t$ is the distribution $p_t = H(\ell_0, \ldots, \ell_{t-1})$ on $X$, read from the strict prefix of the loss sequence (the empty prefix in round $0$). It depends only on the losses of rounds before $t$.

## Related topics

- [Decision congr](decision-congr.md)

## Sources

- Avrim Blum and Yishay Mansour, "Learning, Regret Minimization, and Equilibria", in N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), Algorithmic Game Theory, Cambridge University Press, 2007, Chapter 4.

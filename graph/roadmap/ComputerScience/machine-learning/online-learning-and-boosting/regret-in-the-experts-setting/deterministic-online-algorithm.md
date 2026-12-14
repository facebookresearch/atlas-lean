# Deterministic online algorithm

A *deterministic online algorithm* on a finite nonempty set $X$ of experts is a rule that chooses an expert $x_t \in X$ from each round $t$ and history $(\ell_0, \ldots, \ell_{t-1})$ of earlier loss vectors in $[0,1]^X$. It defines the [causal online algorithm](causal-online-experts-algorithm.md) that puts all probability on the chosen expert.

## Sources

- Avrim Blum and Yishay Mansour, "Learning, Regret Minimization, and Equilibria", in N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), Algorithmic Game Theory, Cambridge University Press, 2007, Chapter 4.

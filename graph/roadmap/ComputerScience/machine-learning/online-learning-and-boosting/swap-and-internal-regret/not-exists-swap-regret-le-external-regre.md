# No bound on swap regret in terms of external regret

On three actions, there is no function
$f : \mathbb{R} \to \mathbb{R}$ with $R_{\mathrm{swap}}^T \le f(R_{\mathrm{ext}}^T)$ for every
horizon $T$, all deterministic plays, each round's weights being the point mass at one action,
and all binary losses $\ell_t \in \{0, 1\}^3$, where $R_{\mathrm{swap}}^T$ is the swap regret and
$R_{\mathrm{ext}}^T$ the external regret.

## Sources

- derived here, for Exercise 4.2 of A. Blum and Y. Mansour, "Learning, Regret Minimization, and Equilibria", Chapter 4 of *Algorithmic Game Theory*, Cambridge University Press, 2007 (numbering of the authors' copy, the version read), p. 28, which asks for an example, even with three actions, in which the ratio of swap to external regret is unbounded, and gives no proof.

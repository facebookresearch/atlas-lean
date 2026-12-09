# Almost sure version of the robust growth min–max

For the [robust asymptotic growth problem](robust-asymptotic-growth-problem.md), with $\eta^*$ and $V^*$ as in the [min–max theorem](robust-growth-optimal-wealth-and-min-max-value.md), let

$$\Pi^*_{\mathrm{a.s.}} = \{P \in \Pi : \liminf_{t \to \infty} t^{-1}\log\eta^*(X_t) \ge 0 \ P\text{-a.s.}\}$$

and, for $P \in \Pi$ and $V \in \mathcal V$, let

$$g_{\mathrm{a.s.}}(V; P) = \sup\{\gamma : \liminf_{t \to \infty} t^{-1}\log V_t \ge \gamma \ P\text{-a.s.}\}.$$

Then $g_{\mathrm{a.s.}}(V^*; P) \ge \lambda^*$ for all $P \in \Pi^*_{\mathrm{a.s.}}$, and

$$\lambda^* = \sup_{V \in \mathcal V}\inf_{P \in \Pi^*_{\mathrm{a.s.}}} g_{\mathrm{a.s.}}(V; P) = \inf_{P \in \Pi^*_{\mathrm{a.s.}}}\sup_{V \in \mathcal V} g_{\mathrm{a.s.}}(V; P).$$

## Depends on

- [Robust asymptotic growth problem](robust-asymptotic-growth-problem.md)

## Proof depends on

- [Robust growth-optimal wealth and the min–max value](robust-growth-optimal-wealth-and-min-max-value.md)

## Proof route

The lower bound for $V^*$ follows from its representation and the definition of $\Pi^*_{\mathrm{a.s.}}$. For the upper bound, the measures $P^*_n$ from the min–max proof lie in $\Pi^*_{\mathrm{a.s.}}$, since $\eta^*$ is bounded above and below on $E_n$, and the numéraire property of $e^{\lambda^*_n t}\eta^*_n(X_t)$ under $P^*_n$ together with the convergence of nonnegative supermartingales bounds the almost sure growth of every $V \in \mathcal V$ by $\lambda^*_n \downarrow \lambda^*$.

## Sources

- C. Kardaras and S. Robertson, "Robust maximization of asymptotic growth", *The Annals of Applied Probability* 22(4):1576–1610, 2012, <https://doi.org/10.1214/11-AAP802>, read from the IMS electronic reprint arXiv:1005.3454v4, which differs from the original only in pagination and typographic detail: Section 2.2, Proposition 2.3 and its proof.

# Bolthausen's iterative Gaussian conditioning lemma

Conditioning a GOE matrix $W$ on the linear observations $W Q = Y$ decomposes $W$ into an explicit deterministic projection onto the column space of $Q$ plus an independent GOE matrix acting on its orthogonal complement.

Let $n \ge 2$ and $1 \le t < n$, let $W \sim \mathrm{GOE}(n)$ be a real symmetric Gaussian matrix with independent entries on and above the diagonal having $\operatorname{Var}(W_{ij}) = (1 + \delta_{ij}) / n$, and let $Q \in \mathbb{R}^{n \times t}$ be a deterministic (or $\mathcal{F}_t$-measurable) matrix with full column rank $t$. Let $P_Q := Q (Q^\top Q)^{-1} Q^\top$ be the orthogonal projection onto $\operatorname{col}(Q) \subset \mathbb{R}^n$ and $P_Q^\perp := I_n - P_Q$ the orthogonal projection onto $\operatorname{col}(Q)^\perp$.

**Lemma (Bolthausen, 2014, Lemma 2; Bayati–Montanari, 2011, Lemma 1).** Consider the linear constraint event $\{W Q = Y\}$ (where $Y \in \mathbb{R}^{n \times t}$ satisfies the symmetry compatibility condition $Q^\top Y = Y^\top Q$). Let $\widetilde{W} \sim \mathrm{GOE}(n)$ be an independent copy of $W$. Then the conditional distribution of $W$ given the $\sigma$-algebra $\mathcal{G} = \sigma(W Q)$ coincides with the law of

$$
W \;\Big|\; \{W Q = Y\} \;\stackrel{d}{=}\; P_Q^\perp \widetilde{W} P_Q^\perp + W_{\mathrm{det}}(Q, Y),
$$

where the deterministic (conditional-expectation) matrix $W_{\mathrm{det}}(Q, Y) := \mathbb{E}[W \mid W Q = Y]$ is given explicitly by

$$
W_{\mathrm{det}}(Q, Y) = P_Q W + W P_Q - P_Q W P_Q = Y (Q^\top Q)^{-1} Q^\top + Q (Q^\top Q)^{-1} Y^\top - Q (Q^\top Q)^{-1} (Q^\top Y) (Q^\top Q)^{-1} Q^\top.
$$

In particular, for any new vector $m \in \mathbb{R}^n$ decomposed as $m = P_Q m + P_Q^\perp m$, the conditional law of $W m$ given $W Q = Y$ is

$$
W m \;\Big|\; \{W Q = Y\} \;\stackrel{d}{=}\; P_Q^\perp \widetilde{W} (P_Q^\perp m) + Q (Q^\top Q)^{-1} Y^\top (P_Q^\perp m) + Y (Q^\top Q)^{-1} Q^\top m.
$$

The first term $P_Q^\perp \widetilde{W} (P_Q^\perp m)$ is freshly independent Gaussian noise of entrywise variance $\|P_Q^\perp m\|_2^2 / n$ (up to a rank-$t$ projection), while the second term $Q (Q^\top Q)^{-1} Y^\top (P_Q^\perp m)$ produces the exact Onsager reaction term $-b_t f_{t-1}(x^{t-1})$ in AMP and TAP iterations.

## Depends on

- [Approximate Message Passing (AMP) and the Onsager reaction term](approximate-message-passing-and-onsager-term.md): symmetric AMP iteration and Onsager reaction term

## Proof depends on

- [The conditional distribution kernel is a regular conditional distribution](../../../Probability/foundations/regular-conditional-distributions/cond-distrib-is-regular-conditional-dist.md): regular conditional distribution for jointly Gaussian linear projections

## Sources

- E. Bolthausen, "An Iterative Construction of Solutions of the TAP Equations for the Sherrington–Kirkpatrick Model", *Communications in Mathematical Physics* 325 (2014), 333–366, Lemma 2, [doi:10.1007/s00220-013-1862-3](https://doi.org/10.1007/s00220-013-1862-3).
- M. Bayati and A. Montanari, "The Dynamics of Message Passing on Dense Graphs, with Applications to Compressed Sensing", *IEEE Transactions on Information Theory* 57 (2011), 764–785, Lemma 1, [doi:10.1109/TIT.2010.2094817](https://doi.org/10.1109/TIT.2010.2094817).
- O. Y. Feng, R. Venkataramanan, C. Rush, and R. J. Samworth, "A Unifying Tutorial on Approximate Message Passing", *Foundations and Trends in Machine Learning* 15 (2022), 335–536, Lemma 2.1, [doi:10.1561/2200000092](https://doi.org/10.1561/2200000092).

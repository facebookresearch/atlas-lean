# Time-reversal symmetrization of a Markov chain

**Time reversal and symmetrization of a Markov chain** (Keck, Barry, Doeller and Jost 2025, Sections 2.4 and 4.2). Let $P$ be a real row-stochastic matrix on a finite state space $\mathcal S$ (nonnegative entries, each row summing to $1$), and let $\pi$ be a probability vector on $\mathcal S$ with $\pi(s) > 0$ for every $s$ and $\pi P = \pi$. Write $\Pi = \operatorname{diag}(\pi)$ and $\langle x, y\rangle_\pi = x^\top \Pi y$ for real vectors $x, y$ on $\mathcal S$. The **backward** (time-reversed) chain is the matrix

$$P^{\mathrm{backward}}_{s,s'} = \frac{\pi(s')\,P_{s',s}}{\pi(s)}, \qquad s, s' \in \mathcal S.$$

Then:

1. $P^{\mathrm{backward}} = \Pi^{-1}P^\top\Pi$.
2. $P^{\mathrm{backward}}$ is the law of the earlier of two consecutive states of the chain started from $\pi$, given the later one: if $S_t$ and $S_{t+1}$ are maps from a measure space with measure $\mu$ to $\mathcal S$, with measurable fibres, such that $\mu(S_t = a, S_{t+1} = b) = \pi(a)P_{a,b}$ for all $a, b$, then $\mu(S_t = s' \mid S_{t+1} = s) = P^{\mathrm{backward}}_{s,s'}$ for all $s, s'$.
3. $P^{\mathrm{backward}}$ is row-stochastic and $\pi P^{\mathrm{backward}} = \pi$.
4. $P^{\mathrm{backward}}$ is the adjoint of $P$ for $\langle\cdot,\cdot\rangle_\pi$: a real matrix $A$ on $\mathcal S$ satisfies $\langle Ax, y\rangle_\pi = \langle x, Py\rangle_\pi$ for all real vectors $x, y$ if and only if $A = P^{\mathrm{backward}}$.
5. $P^{\mathrm{backward}} = P$ if and only if the chain satisfies detailed balance, $\pi(s)P_{s,s'} = \pi(s')P_{s',s}$ for all $s, s'$.
6. For all real $\alpha, \beta \ge 0$ with $\alpha + \beta > 0$, the mixture $P_{\alpha,\beta} = \frac{\alpha}{\alpha+\beta}P + \frac{\beta}{\alpha+\beta}P^{\mathrm{backward}}$ is row-stochastic and $\pi P_{\alpha,\beta} = \pi$.
7. The **symmetrized chain** $P^{\mathrm{sym}} = \tfrac12(P + P^{\mathrm{backward}})$ satisfies detailed balance with $\pi$ and is self-adjoint for $\langle\cdot,\cdot\rangle_\pi$: $\langle P^{\mathrm{sym}}x, y\rangle_\pi = \langle x, P^{\mathrm{sym}}y\rangle_\pi$ for all real vectors $x, y$.

## Sources

- J. Keck, C. Barry, C. F. Doeller and J. Jost, *Impact of symmetry in local learning rules on predictive neural representations and generalization in spatial navigation*, PLoS Computational Biology 21 (2025), e1013056, Section 2.4, Eq. (19); Section 4.2, Eqs. (37)–(41) and (43)–(48). <https://doi.org/10.1371/journal.pcbi.1013056> (PMCID: PMC12184951)

The backward entry follows from the stationary conditional probability in Eq. (41) and agrees with the matrix formula in Eq. (43); the printed ratio in Eq. (42) is inverted. Eq. (19) defines the mixture. Item 6, which the linked theorem proves, adds that its entries are nonnegative, its rows sum to one and it leaves $\pi$ invariant; the paper does not state these conclusions for the mixture.

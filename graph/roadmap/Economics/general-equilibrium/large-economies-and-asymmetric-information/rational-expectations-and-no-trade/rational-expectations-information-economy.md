# Rational expectations information economy

*Information structure.* Let $\Omega$ be a finite set of states with a common prior $\pi$ satisfying $\pi(\omega) > 0$ for every $\omega \in \Omega$. Each agent $i \in I = \{1, \dots, n\}$ has an information partition $\mathcal{P}_i$ of $\Omega$; $\mathcal{P}_i(\omega)$ is the cell containing $\omega$. The *meet* $\mathcal{M}$ is the finest partition that is coarser than every $\mathcal{P}_i$, and an event $A \subseteq \Omega$ is [common knowledge](../../../../GameTheory/noncooperative-games/common-knowledge-and-the-agreement-theorem/is-common-knowledge-at.md) at $\omega$ when $\mathcal{M}(\omega) \subseteq A$.

*Economy.* There are $\ell$ commodities. Agent $i$ has a state-contingent endowment $e_i \colon \Omega \to \mathbb{R}^\ell_+$, which is $\mathcal{P}_i$-measurable (constant on every cell of $\mathcal{P}_i$), and a state-dependent utility $v_i \colon \mathbb{R}^\ell_+ \times \Omega \to \mathbb{R}$, continuous and concave in the bundle. For a state-contingent bundle $x_i \colon \Omega \to \mathbb{R}^\ell_+$, the ex ante and interim expected utilities are

$$
U_i(x_i) = \sum_{\omega \in \Omega} \pi(\omega)\, v_i\bigl(x_i(\omega), \omega\bigr), \qquad U_i(x_i \mid C) = \frac{1}{\pi(C)} \sum_{\omega \in C} \pi(\omega)\, v_i\bigl(x_i(\omega), \omega\bigr)
$$

for an event $C$ with $\pi(C) > 0$.

*Allocations and trades.* A *feasible allocation* is a family $y = (y_i)_{i \in I}$ of maps $y_i \colon \Omega \to \mathbb{R}^\ell_+$ with $\sum_i y_i(\omega) = \sum_i e_i(\omega)$ for every $\omega$. The allocation $e$ is *ex ante Pareto optimal* if no feasible allocation $y$ satisfies $U_i(y_i) \ge U_i(e_i)$ for all $i$ with strict inequality for some $i$. A *trade* is a family $t = (t_i)_{i \in I}$ of maps $t_i \colon \Omega \to \mathbb{R}^\ell$ such that $e + t$ is a feasible allocation. The trade $t$ is *acceptable to agent $i$ at $\omega$* if

$$
U_i\bigl(e_i + t_i \mid \mathcal{P}_i(\omega)\bigr) \ge U_i\bigl(e_i \mid \mathcal{P}_i(\omega)\bigr).
$$

*Rational expectations equilibrium.* A *price function* is a map $P \colon \Omega \to \mathbb{R}^\ell_+ \setminus \{0\}$. A rational expectations equilibrium is a price function $P$ and a feasible allocation $x$ such that, for every agent $i$ and state $\omega$, with $C_i(\omega) = \mathcal{P}_i(\omega) \cap P^{-1}\bigl(P(\omega)\bigr)$ the information of agent $i$ refined by the observed price:

- $x_i$ is constant on $C_i(\omega)$ and satisfies the budget constraint $P(\omega) \cdot x_i(\omega) \le P(\omega) \cdot e_i(\omega)$;
- the bundle $x_i(\omega)$ maximizes $\sum_{\omega' \in C_i(\omega)} \pi(\omega')\, v_i(z, \omega')$ over bundles $z \in \mathbb{R}^\ell_+$ satisfying the same budget constraint.

The equilibrium is *fully revealing* if $P(\omega)$ determines the pooled information cell $\bigcap_i \mathcal{P}_i(\omega)$.

## Remarks

An information economy is a [pure exchange economy](../../first-welfare-theorem/exchange-economy.md) with uncertainty in which traders hold different private information about the state of the world but share a common prior. It refines the complete-information model of the [Arrow–Debreu contingent-claims equilibrium](../../uncertainty-and-incomplete-markets/arrow-debreu-contingent-claims/arrow-debreu-contingent-claims-equilibrium.md) by letting each trader condition only on what that trader knows, possibly including what market prices reveal. Models with a continuum of states, such as the Gaussian model of Grossman and Stiglitz, use the same definition with conditional expectations in place of finite sums.

## Depends on

- [Pure exchange economy](../../first-welfare-theorem/exchange-economy.md)
- [Common knowledge](../../../../GameTheory/noncooperative-games/common-knowledge-and-the-agreement-theorem/is-common-knowledge-at.md)

## Sources

- Paul Milgrom and Nancy Stokey, "Information, trade and common knowledge", *Journal of Economic Theory* 26(1):17–27, 1982, [doi:10.1016/0022-0531(82)90046-1](https://doi.org/10.1016/0022-0531(82)90046-1), Section 2: information partitions, the meet, common knowledge and trades.
- Sanford J. Grossman, "On the Efficiency of Competitive Stock Markets Where Trades Have Diverse Information", *The Journal of Finance* 31(2):573–585, 1976, [doi:10.1111/j.1540-6261.1976.tb01907.x](https://doi.org/10.1111/j.1540-6261.1976.tb01907.x).
- Markus K. Brunnermeier, *Asset Pricing under Asymmetric Information*, Oxford University Press, 2001, [doi:10.1093/0198296983.001.0001](https://doi.org/10.1093/0198296983.001.0001), Section 1.2.1, "Rational Expectations Equilibrium", pp. 14–16.

# Taxation principle

Let $\iota$ be a set of agents and $\Omega$ a set of outcomes. Each agent $i$ has a set $V_i$ of possible reports, each report $v \in V_i$ with a valuation $\mathrm{val}_i(v) : \Omega \to \mathbb{R}$; for a valuation domain $V_i \subseteq \mathbb{R}^\Omega$, $\mathrm{val}_i$ is the inclusion. Let $M = (f, p)$ be a direct quasilinear mechanism with outcome rule $f : \prod_j V_j \to \Omega$ and payments $p : \prod_j V_j \to \mathbb{R}^\iota$, in which agent $i$ with report $v$ gets the [quasilinear utility](../the-taxation-principle/quasilinear-utility.md) $\mathrm{val}_i(v)(a) - x_i$ from an outcome $a$ and a payment vector $x$. For a profile $b_{-i}$ of the other agents' reports and $v \in V_i$, write $(v, b_{-i})$ for the profile in which agent $i$ reports $v$.

Then $M$ is [dominant-strategy incentive compatible](../revelation-principle/is-dominant-strategy-incentive-compatibl.md) if and only if it [has taxation menus](../the-taxation-principle/has-taxation-menus.md): for every agent $i$ and every profile $b_{-i}$ of the others' reports there are outcome prices $\pi : \Omega \to \mathbb{R}$ such that for all $v \in V_i$, agent $i$'s payment at $(v, b_{-i})$ equals $\pi(f(v, b_{-i}))$ and $f(v, b_{-i})$ maximizes $\mathrm{val}_i(v)(a) - \pi(a)$ over the range $\{f(v', b_{-i}) : v' \in V_i\}$. No finiteness or nonemptiness is assumed of the sets of reports or of outcomes.

## Sources

- Noam Nisan, "Introduction to Mechanism Design (for Computer Scientists)", Algorithmic Game Theory, Cambridge University Press, 2007: Definition 9.15 (p. 218) and Section 9.5.1, Proposition 9.27 (p. 226).

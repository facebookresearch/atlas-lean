# Hold-up model with specific investment and renegotiation

Two parties sign a contract, make relation-specific investments that a court cannot verify, observe an unverifiable state, and then trade under the contract or renegotiate it. This page fixes the timing, payoffs and renegotiation convention used by the incomplete-contracts results.

**Setting.** A buyer $B$ and a seller $S$ are risk neutral. At date $0$ they sign a contract. At date $1$ the buyer chooses investment $\beta\in[0,\bar\beta]$ and the seller $\sigma\in[0,\bar\sigma]$, at private costs $\beta$ and $\sigma$. At date $2$ a state $\omega\in\Omega$ is drawn from a probability measure $P$ independent of investments. At date $3$ a trade $x\in X$ is carried out, where $X$ is a compact set containing the no-trade point $0$, and a price $p\in\mathbb{R}$ is paid by $B$ to $S$. Payoffs are

$$
v(x,\beta,\sigma,\omega)-p-\beta\quad\text{and}\quad p-c(x,\beta,\sigma,\omega)-\sigma,
$$

with $v(0,\cdot)=c(0,\cdot)=0$, both functions continuous in $x$.

**Definition (Hold-up model).** Investments and the state are observed by both parties but are not verifiable, so a contract can condition only on messages and on the trade. The contract determines a status-quo outcome $(x_0,p_0)$ as a function of messages. Renegotiation: the parties may replace $(x_0,p_0)$ by any outcome; the ex post surplus

$$
W(\beta,\sigma,\omega)=\max_{x\in X}\big[v(x,\beta,\sigma,\omega)-c(x,\beta,\sigma,\omega)\big]
$$

is always realized, and the buyer receives the fraction $\alpha\in[0,1]$ of the renegotiation gain $W-(v(x_0)-c(x_0))$, the seller the rest. First-best investments maximize $\mathbb{E}[W(\beta,\sigma,\omega)]-\beta-\sigma$. The null contract has status quo $(0,0)$ in every state. Investment is selfish if each party's investment enters only its own payoff function ($v$ independent of $\sigma$ and $c$ independent of $\beta$), and cooperative otherwise.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Maskin and Tirole (1999), Unforeseen Contingencies and Incomplete Contracts, Review of Economic Studies 66, 83–114](https://doi.org/10.1111/1467-937x.00079)
- [Segal (1999), Complexity and Renegotiation: A Foundation for Incomplete Contracts, Review of Economic Studies 66, 57–82](https://doi.org/10.1111/1467-937x.00078)

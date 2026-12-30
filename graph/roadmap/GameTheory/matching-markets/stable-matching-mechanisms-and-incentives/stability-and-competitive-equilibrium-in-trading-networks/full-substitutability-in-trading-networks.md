# Full substitutability in trading networks

In a [trading network](trading-networks-with-transferable-utility.md), fix an agent $i$. Call $\Omega_{\to i}$ the trades $i$ buys (its *inputs*) and $\Omega_{i \to}$ those it sells (its *outputs*). The following conditions concern only sets of contracts and price vectors at which $i$'s choice or demand is single-valued.

1. *Choice language.* $i$'s preferences are *choice-language fully substitutable* (CFS) if, whenever $|C_i(Y)| = |C_i(Z)| = 1$ with unique choices $Y^*$ and $Z^*$:
    - if $Y_{i \to} = Z_{i \to}$ and $Y_{\to i} \subseteq Z_{\to i}$, then every input contract rejected from $Y$ is rejected from $Z$ (that is, $Y_{\to i} \setminus Y^*$ is contained in $Z_{\to i} \setminus Z^*$), and $Y^*_{i \to} \subseteq Z^*_{i \to}$;
    - symmetrically with inputs and outputs exchanged.
2. *Demand language.* $i$'s preferences are *demand-language fully substitutable* (DFS) if, whenever $|D_i(p)| = |D_i(p')| = 1$ with unique demands $\Psi$ and $\Psi'$:
    - if $p$ and $p'$ agree on $\Omega_{i \to}$ and $p \ge p'$ on $\Omega_{\to i}$, then every input in $\Psi'$ whose price is the same at $p$ and $p'$ is in $\Psi$, and $\Psi_{i \to} \subseteq \Psi'_{i \to}$;
    - if $p$ and $p'$ agree on $\Omega_{\to i}$ and $p \le p'$ on $\Omega_{i \to}$, then every output in $\Psi'$ whose price is the same at $p$ and $p'$ is in $\Psi$, and $\Psi_{\to i} \subseteq \Psi'_{\to i}$.
3. *Indicator language.* For $\Psi \subseteq \Omega_i$, let $e(\Psi) \in \{-1, 0, 1\}^{\Omega_i}$ have $e_\omega(\Psi) = 1$ for $\omega \in \Psi_{\to i}$, $-1$ for $\omega \in \Psi_{i \to}$, and $0$ otherwise. $i$'s preferences are *indicator-language fully substitutable* (IFS) if, whenever $|D_i(p)| = |D_i(p')| = 1$ with unique demands $\Psi, \Psi'$ and $p \le p'$, $e_\omega(\Psi) \le e_\omega(\Psi')$ for every $\omega \in \Omega_i$ with $p_\omega = p'_\omega$.
4. *Indirect utility.* The indirect utility $V_i(p) = \max_{\Psi \subseteq \Omega_i} U_i([\Psi; p])$ is *submodular* if $V_i(p \wedge p') + V_i(p \vee p') \le V_i(p) + V_i(p')$ for all $p, p'$, with $\wedge$ and $\vee$ the pointwise minimum and maximum.

## Depends on

- [Trading networks with transferable utility](trading-networks-with-transferable-utility.md)
- [Feasible sets of contracts in a trading network](feasible-sets-of-contracts-in-a-trading-network.md)
- [Contracts that involve an agent in a trading network](contracts-that-involve-an-agent-in-a-trading-network.md)
- [Outcome of an arrangement in a trading network](outcome-of-an-arrangement-in-a-trading-network.md)
- [Quasilinear utility in a trading network](quasilinear-utility-in-a-trading-network.md)
- [Choice correspondence in a trading network](choice-correspondence-in-a-trading-network.md)
- [Demand correspondence in a trading network](demand-correspondence-in-a-trading-network.md)

## Proof depends on

None: a definition has no proof.

## Sources

- John William Hatfield, Scott Duke Kominers, Alexandru Nichifor, Michael Ostrovsky and Alexander Westkamp, "Stability and Competitive Equilibrium in Trading Networks", Journal of Political Economy 121(5) (2013), 966–1005, as numbered in the authors' manuscript, Section 3.1, Definitions 3–6. <https://doi.org/10.1086/673402>

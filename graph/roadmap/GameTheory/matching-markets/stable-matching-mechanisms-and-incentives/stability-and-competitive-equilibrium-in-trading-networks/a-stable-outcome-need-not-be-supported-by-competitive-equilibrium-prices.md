# A stable outcome need not be supported by competitive equilibrium prices

Consider the [trading network](trading-networks-with-transferable-utility.md) with two agents $i$ and $j$ and two trades $\chi$ and $\psi$, both sold by $i$ to $j$. The valuations are:

| $\Psi$ | $\emptyset$ | $\{\chi\}$ | $\{\psi\}$ | $\{\chi, \psi\}$ |
|---|---|---|---|---|
| $u_i(\Psi)$ | $0$ | $-4$ | $-4$ | $-4$ |
| $u_j(\Psi)$ | $0$ | $3$ | $3$ | $3$ |

Then the empty outcome is [stable](stability-and-competitive-equilibrium-in-trading-networks.md), but there is no competitive equilibrium, so no price vector supports it.

## Depends on

- [Stability and competitive equilibrium in trading networks](stability-and-competitive-equilibrium-in-trading-networks.md)

## Proof depends on

- [Competitive equilibria in trading networks are efficient and stable](competitive-equilibria-in-trading-networks-are-efficient-and-stable.md)

*The empty outcome is stable.* It is individually rational. Suppose a nonempty feasible $Z$ blocks it.

- If $Z = \{(\chi, q)\}$, then $i$ chooses it only if $q > 4$, and $j$ only if $q < 3$. The case of $\psi$ is the same.
- If $Z = \{(\chi, q), (\psi, r)\}$, then $i$ chooses both only if $q + r - 4 > 0$, $q + r - 4 > q - 4$ and $q + r - 4 > r - 4$, so $r > 0$. Agent $j$ chooses both only if $3 - q - r > 3 - q$, so $r < 0$.

So nothing blocks.

*No competitive equilibrium.* The total value is $0$ for $\emptyset$ and $-1$ for every other set, so $\emptyset$ is the only efficient set. As competitive equilibrium trades are efficient, an equilibrium would be $[\emptyset; p]$.

- Agent $j$ must not want to buy $\chi$ or $\psi$, so $p_\chi \ge 3$ and $p_\psi \ge 3$.
- Agent $i$ must not want to sell both, so $p_\chi + p_\psi \le 4$.
- These are incompatible.

## Sources

- John William Hatfield, Scott Duke Kominers, Alexandru Nichifor, Michael Ostrovsky and Alexander Westkamp, "Stability and Competitive Equilibrium in Trading Networks", Journal of Political Economy 121(5) (2013), 966–1005, as numbered in the authors' manuscript, Section 4.3, Example 1. <https://doi.org/10.1086/673402>

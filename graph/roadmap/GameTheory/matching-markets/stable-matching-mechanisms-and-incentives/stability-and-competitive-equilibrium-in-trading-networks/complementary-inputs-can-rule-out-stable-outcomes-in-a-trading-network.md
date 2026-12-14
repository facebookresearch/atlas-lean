# Complementary inputs can rule out stable outcomes in a trading network

Consider the [trading network](trading-networks-with-transferable-utility.md) with four agents $i, j, k, l$ and four trades:

- $\psi$ and $\hat\psi$ are sold by $k$ to $i$ and to $j$;
- $\omega$ and $\hat\omega$ are sold by $l$ to $i$ and to $j$.

The valuations are as follows, with every agent's valuation of $\emptyset$ equal to $0$.

- Agent $i$ wants both inputs together: $u_i(\{\psi, \omega\}) = 1$, and $u_i(\{\psi\}) = u_i(\{\omega\}) = 0$.
- Each seller can sell at most one unit: $u_k(\{\psi\}) = u_k(\{\hat\psi\}) = 0$ and $u_k(\{\psi, \hat\psi\}) = -\infty$, and the same for $l$ with $\omega, \hat\omega$.
- Agent $j$ values one or both of $\hat\psi, \hat\omega$ at $\tfrac34$.

Then this network has no [stable](stability-and-competitive-equilibrium-in-trading-networks.md) outcome, and hence no competitive equilibrium.

## Sources

- John William Hatfield, Scott Duke Kominers, Alexandru Nichifor, Michael Ostrovsky and Alexander Westkamp, "Stability and Competitive Equilibrium in Trading Networks", Journal of Political Economy 121(5) (2013), 966–1005, as numbered in the authors' manuscript, Section 4.4, Example 2, the example used for Corollary 1; in the published version, Section III.C, Example 2, p. 984, and Corollary 1, p. 985. <https://doi.org/10.1086/673402>

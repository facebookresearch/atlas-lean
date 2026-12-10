# Complementary inputs can rule out stable outcomes in a trading network

Consider the [trading network](trading-networks-with-transferable-utility.md) with four agents $i, j, k, l$ and four trades:

- $\psi$ and $\hat\psi$ are sold by $k$ to $i$ and to $j$;
- $\omega$ and $\hat\omega$ are sold by $l$ to $i$ and to $j$.

The valuations are as follows, with every agent's valuation of $\emptyset$ equal to $0$.

- Agent $i$ wants both inputs together: $u_i(\{\psi, \omega\}) = 1$, and $u_i(\{\psi\}) = u_i(\{\omega\}) = 0$.
- Each seller can sell at most one unit: $u_k(\{\psi\}) = u_k(\{\hat\psi\}) = 0$ and $u_k(\{\psi, \hat\psi\}) = -\infty$, and the same for $l$ with $\omega, \hat\omega$.
- Agent $j$ values one or both of $\hat\psi, \hat\omega$ at $\tfrac34$.

Then this network has no [stable](stability-and-competitive-equilibrium-in-trading-networks.md) outcome, and hence no competitive equilibrium.

## Depends on

- [Stability and competitive equilibrium in trading networks](stability-and-competitive-equilibrium-in-trading-networks.md)

## Proof depends on

- [Competitive equilibria in trading networks are efficient and stable](competitive-equilibria-in-trading-networks-are-efficient-and-stable.md)

Let $A$ be an individually rational outcome. Then $k$ sells at most one of $\psi, \hat\psi$, and $l$ at most one of $\omega, \hat\omega$, since an agent with value $-\infty$ would rather drop everything. Individual rationality also makes every seller's price nonnegative. In each case a set $Z$ of new contracts blocks $A$. Each agent of $Z$ then has a unique choice from $Z \cup A$, and it contains its contracts in $Z$.

- *No trade with $i$ or $j$.* Let $Z = \{(\psi, \tfrac78), (\omega, \tfrac1{16})\}$.
    - Agent $i$ gets $1 - \tfrac{15}{16} > 0$ from both contracts and less from one alone.
    - Agents $k$ and $l$ gain $\tfrac78$ and $\tfrac1{16}$.
- *Only $\hat\psi$, or $\hat\psi$ and $\hat\omega$, are traded.*
    - Agent $j$'s individual rationality gives the price of $\hat\psi$ at most $\tfrac34$. With both, dropping one gives prices $\le 0$, hence $0$.
    - The same $Z$ blocks: $k$ prefers $\tfrac78$ to its price, $l$ prefers $\tfrac1{16}$ to nothing or to $0$, and $i$ is as before.
    - If only $\hat\omega$ is traded, the mirrored set $\{(\psi, \tfrac1{16}), (\omega, \tfrac78)\}$ blocks in the same way.
- *$i$ buys exactly one input, say $\psi$ at price $p$.*
    - Individual rationality for $i$ and $k$ gives $p = 0$. Agent $l$ sells nothing, or sells $\hat\omega$ at a price $t \le \tfrac34$.
    - Let $Z = \{(\omega, x)\}$ with $t < x < 1$, where $t = 0$ if $l$ sells nothing.
    - Then $l$ chooses $(\omega, x)$ alone, and $i$ chooses $\{(\psi, 0), (\omega, x)\}$, worth $1 - x > 0$.
    - The case of $\omega$ is symmetric.
- *$i$ buys both inputs, at prices $p$ and $q$.*
    - Individual rationality for $i$ gives $p + q \le 1$, so one price is at most $\tfrac12$, say $q$.
    - Then $Z = \{(\hat\omega, \tfrac58)\}$ blocks: $l$ prefers $\tfrac58$ to $q$, and $j$ gains $\tfrac34 - \tfrac58 > 0$.

Every outcome that is not individually rational is unstable by definition. So no outcome is stable, and since a competitive equilibrium induces a stable outcome, there is no competitive equilibrium.

## Sources

- John William Hatfield, Scott Duke Kominers, Alexandru Nichifor, Michael Ostrovsky and Alexander Westkamp, "Stability and Competitive Equilibrium in Trading Networks", Journal of Political Economy 121(5) (2013), 966–1005, as numbered in the authors' manuscript, Section 4.4, Example 2, the example used for Corollary 1. <https://doi.org/10.1086/673402>

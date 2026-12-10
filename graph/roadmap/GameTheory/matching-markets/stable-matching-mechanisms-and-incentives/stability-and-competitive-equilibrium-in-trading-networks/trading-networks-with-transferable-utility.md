# Trading networks with transferable utility

A *trading network* has a finite set $I$ of agents and a finite set $\Omega$ of *trades*. Each trade $\omega$ has a seller $s(\omega)$ and a buyer $b(\omega) \ne s(\omega)$. Several trades may have the same seller and buyer, and trades may form cycles.

- A *contract* is a pair $x = (\omega, p_\omega)$ of a trade and a price $p_\omega \in \mathbb R$. For a set $Y$ of contracts:
    - $\tau(Y)$ is the set of its trades;
    - $Y_{\to i}$ and $Y_{i \to}$ are its contracts in which $i$ is the buyer and the seller;
    - $Y_i = Y_{\to i} \cup Y_{i \to}$;
    - $a(Y)$ is the set of agents named in it.
- $Y$ is *feasible* if no trade appears in two of its contracts. An *outcome* is a feasible set of contracts.
- An *arrangement* $[\Psi; p]$ is a set $\Psi \subseteq \Omega$ of trades together with a price vector $p \in \mathbb R^\Omega$ for all trades. Its outcome is $\kappa([\Psi; p]) = \{(\psi, p_\psi) : \psi \in \Psi\}$.

Each agent $i$ has a valuation $u_i$ on sets of trades, depending only on the trades $\Psi_i$ that involve $i$. It may take the value $-\infty$, but $u_i(\emptyset)$ is finite. Utility is quasilinear:

$$U_i(Y) = u_i(\tau(Y)) + \sum_{(\omega, p_\omega) \in Y_{i \to}} p_\omega - \sum_{(\omega, p_\omega) \in Y_{\to i}} p_\omega$$

for a feasible $Y$, and $U_i([\Psi; p]) = U_i(\kappa([\Psi; p]))$.

The *choice correspondence* $C_i(Y)$ is the set of feasible $Z \subseteq Y_i$ maximizing $U_i(Z)$. The *demand correspondence* $D_i(p)$ is the set of $\Psi \subseteq \Omega_i$ maximizing $U_i([\Psi; p])$.

## Depends on

None: the model uses only finite sets, real prices and extended-real valuations.

## Proof depends on

None: a definition has no proof.

## Sources

- John William Hatfield, Scott Duke Kominers, Alexandru Nichifor, Michael Ostrovsky and Alexander Westkamp, "Stability and Competitive Equilibrium in Trading Networks", Journal of Political Economy 121(5) (2013), 966–1005, as numbered in the authors' manuscript, Section 2 and Section 2.1. <https://doi.org/10.1086/673402>

# Choice-language full substitutability implies demand-language full substitutability

In a [trading network](trading-networks-with-transferable-utility.md), if an agent's preferences are choice-language fully substitutable, they are demand-language fully substitutable. Indicator-language full substitutability also implies demand-language full substitutability. The conditions are those of [full substitutability](full-substitutability-in-trading-networks.md).

## Depends on

- [Full substitutability in trading networks](full-substitutability-in-trading-networks.md)

## Proof depends on

None beyond the statement prerequisites.

*From choices to demands.* For a price vector $p$, let $X_i(p)$ be the set of contracts available to $i$ at $p$:

- the contracts $(\omega, r)$ with $\omega \in \Omega_{\to i}$ and $r \ge p_\omega$;
- the contracts $(\omega, r)$ with $\omega \in \Omega_{i \to}$ and $r \le p_\omega$.

Some demanded set has finite value, as $u_i(\emptyset)$ is finite. In an optimal feasible subset of $X_i(p)$, an input bought above its price, or an output sold below it, could be repriced for a gain. So the choices from $X_i(p)$ are exactly the outcomes $\kappa([\Psi; p])$ with $\Psi \in D_i(p)$.

Take the first case of DFS: $p$ and $p'$ agree on outputs, $p \ge p'$ on inputs, and the demands $\Psi, \Psi'$ are unique.

- Put $Y = X_i(p)$ and $Z = X_i(p')$. Then $Y_{i \to} = Z_{i \to}$ and $Y_{\to i} \subseteq Z_{\to i}$. The unique choices are $Y^* = \kappa([\Psi; p])$ and $Z^* = \kappa([\Psi'; p'])$.
- Let $\omega \in \Psi'_{\to i}$ with $p_\omega = p'_\omega$, and suppose $\omega \notin \Psi$. Then $(\omega, p_\omega)$ is an input contract of $Y$ outside $Y^*$, so by CFS it is outside $Z^*$. But $(\omega, p'_\omega) \in Z^*$, a contradiction.
- Outputs carry the same prices in $Y^*$ and $Z^*$, so $Y^*_{i \to} \subseteq Z^*_{i \to}$ gives $\Psi_{i \to} \subseteq \Psi'_{i \to}$.

The second case is the same with inputs and outputs exchanged.

*From indicators to demands.* In the first case of DFS, lowering the input prices from $p$ to $p'$ is the same as raising them from $p'$ to $p$. So IFS applied to $p' \le p$ gives the following for every $\omega \in \Omega_i$ with $p_\omega = p'_\omega$:

$$e_\omega(\Psi') \le e_\omega(\Psi).$$

- On inputs, this says such an $\omega$ in $\Psi'$ is in $\Psi$.
- On outputs, all prices agree, and it says every output in $\Psi$ is in $\Psi'$.

The second case is symmetric, with IFS applied to $p \le p'$.

## Sources

- John William Hatfield, Scott Duke Kominers, Alexandru Nichifor, Michael Ostrovsky and Alexander Westkamp, "Stability and Competitive Equilibrium in Trading Networks", Journal of Political Economy 121(5) (2013), 966–1005, as numbered in the authors' manuscript, Section 3.2, Theorem 1, and Appendix A, the implications (CFS) ⇒ (DFS) and (IFS) ⇒ (DFS) in the proof of Theorem A.1. <https://doi.org/10.1086/673402>

# Acyclic trading network with bilateral contracts and full substitutability

An acyclic supply-chain trading network generalizes two-sided matching with contracts to multi-tier networks where intermediary firms simultaneously buy upstream contracts and sell downstream contracts under full substitutability.

An **acyclic trading network with bilateral contracts** consists of:

- a finite set of agents $I$ and a finite set of directed bilateral contracts $X$, where each contract $x \in X$ specifies a seller $s(x) \in I$ and a buyer $b(x) \in I$ ($s(x) \neq b(x)$) such that the directed graph on $I$ formed by edges $(s(x), b(x))$ is acyclic (a supply chain);
- for each agent $i \in I$, let $X_i^b = \{x \in X : b(x) = i\}$ be $i$'s upstream (buy) contracts, $X_i^s = \{x \in X : s(x) = i\}$ be $i$'s downstream (sell) contracts, $X_i = X_i^b \cup X_i^s$, let $\succ_i$ be a strict preference of $i$ over subsets of $X_i$, and let $C_i : \mathcal{P}(X_i) \to \mathcal{P}(X_i)$ be the choice function it induces, $C_i(Y)$ being the $\succ_i$-most preferred subset of $Y$ (Ostrovsky 2008, Section I.A);
- **full substitutability** (Ostrovsky 2008; Hatfield–Kominers–Nichifor–Ostrovsky–Westkamp 2013): $C_i$ treats contracts on the **same side** as substitutes and contracts on **opposite sides** as complements, meaning that for all $Y^b \subseteq \tilde{Y}^b \subseteq X_i^b$ and $Y^s \subseteq \tilde{Y}^s \subseteq X_i^s$:

    $$
    C_i^b(\tilde{Y}^b \cup Y^s) \cap Y^b \subseteq C_i^b(Y^b \cup Y^s), \qquad C_i^s(Y^b \cup \tilde{Y}^s) \cap Y^s \subseteq C_i^s(Y^b \cup Y^s),
    $$

    $$
    C_i^s(Y^b \cup Y^s) \subseteq C_i^s(\tilde{Y}^b \cup Y^s), \qquad C_i^b(Y^b \cup Y^s) \subseteq C_i^b(Y^b \cup \tilde{Y}^s).
    $$

    Here $C_i^b(Y) = C_i(Y) \cap X_i^b$ and $C_i^s(Y) = C_i(Y) \cap X_i^s$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Michael Ostrovsky, "Stability in Supply Chain Networks", *American Economic Review* 98(3):897–923, 2008, [doi:10.1257/aer.98.3.897](https://doi.org/10.1257/aer.98.3.897), Sections I–II (pp. 899–904).
- John William Hatfield, Scott Duke Kominers, Alexandru Nichifor, Michael Ostrovsky, and Alexander Westkamp, "Stability and Competitive Equilibrium in Trading Networks", *Journal of Political Economy* 121(5):966–1005, 2013, [doi:10.1086/673402](https://doi.org/10.1086/673402), Section II (Definition of Full Substitutability, pp. 971–975).
- John William Hatfield and Scott Duke Kominers, "Matching in Networks with Bilateral Contracts", *American Economic Journal: Microeconomics* 4(1):176–208, 2012, [doi:10.1257/mic.4.1.176](https://doi.org/10.1257/mic.4.1.176), Section I (pp. 178–183).

# Existence of chain-stable allocations and competitive equilibrium in trading networks

In an acyclic trading network where every agent's choice function satisfies full substitutability, a chain-stable contract allocation exists via a Tarski fixed-point lattice; with continuous transfers and quasilinear utility, full substitutability guarantees existence of Pareto-efficient competitive equilibria.

Consider an [acyclic trading network with bilateral contracts](supply-chain-trading-network-and-full-substitutability.md) $(I, X, (C_i)_{i \in I})$ where every agent's choice function $C_i$ satisfies full substitutability and irrelevance of rejected contracts. A set of contracts $A \subseteq X$ is **chain-stable** if it is individually rational ($C_i(A_i) = A_i$ for all $i \in I$) and admits no blocking directed chain $C = \{x_1, \dots, x_m\} \subseteq X \setminus A$ ($b(x_k) = s(x_{k+1})$) such that every participating agent $i$ chooses all of its chain contracts $C_i^{\mathrm{ch}} = C \cap X_i$ from $A_i \cup C_i^{\mathrm{ch}}$ (i.e., $C_i^{\mathrm{ch}} \subseteq C_i(A_i \cup C_i^{\mathrm{ch}})$).

**Theorem (Ostrovsky 2008, Theorem 1; Hatfield–Kominers–Nichifor–Ostrovsky–Westkamp 2013).**

1. **Chain stability and Tarski lattice:** In every finite acyclic trading network with full-substitutable preferences, the monotone Tarski operator on upstream/downstream offer-set pairs has a nonempty complete lattice of fixed points, each generating a chain-stable outcome; the lowest and highest fixed points give chain-stable networks that are optimal for the suppliers of basic inputs and for the consumers of final outputs respectively (Ostrovsky 2008, Theorem 2).
2. **Competitive equilibrium with transfers:** When contracts carry continuous transfers and agents have quasilinear valuations satisfying full substitutability, a competitive equilibrium $(A^*, p^*)$ exists, every competitive equilibrium allocation is stable (and chain-stable), and every competitive equilibrium allocation maximizes total network surplus (Pareto efficiency).

## Depends on

- [Acyclic trading network with bilateral contracts and full substitutability](supply-chain-trading-network-and-full-substitutability.md)

## Proof depends on

- [Acyclic trading network with bilateral contracts and full substitutability](supply-chain-trading-network-and-full-substitutability.md)

## Expansion

Decomposing this trading-network frontier theorem into self-contained steps requires:

- **Tarski operator on upstream/downstream offer sets:** defining the monotone map $T$ on the product lattice $\mathcal{P}(X) \times \mathcal{P}(X)^{\mathrm{op}}$ tracking rejected upstream and downstream offers, proving monotonicity from full substitutability (same-side substitutes and cross-side complements), and applying Knaster–Tarski fixed points.
- **Equivalence between fixed points and chain stability:** using acyclicity of the supply-chain network to prove that every fixed point of $T$ induces a chain-stable allocation and conversely.
- **Discrete-to-continuous transfer limit:** showing that discrete-price competitive equilibria exist under full substitutability and taking a limit as the price grid refines to obtain continuous-transfer competitive equilibrium and welfare maximization.

## Sources

- Michael Ostrovsky, "Stability in Supply Chain Networks", *American Economic Review* 98(3):897–923, 2008, [doi:10.1257/aer.98.3.897](https://doi.org/10.1257/aer.98.3.897), Sections III–IV, Theorems 1–2 (pp. 905–914).
- John William Hatfield, Scott Duke Kominers, Alexandru Nichifor, Michael Ostrovsky, and Alexander Westkamp, "Stability and Competitive Equilibrium in Trading Networks", *Journal of Political Economy* 121(5):966–1005, 2013, [doi:10.1086/673402](https://doi.org/10.1086/673402), Sections III–V (pp. 976–993).
- John William Hatfield and Scott Duke Kominers, "Matching in Networks with Bilateral Contracts", *American Economic Journal: Microeconomics* 4(1):176–208, 2012, [doi:10.1257/mic.4.1.176](https://doi.org/10.1257/mic.4.1.176), Theorems 1–2 (pp. 183–191).

# Libkin and Hernich-Libkin-Schweikardt: data exchange under closed-world semantics

Under the closed-world assumption, the CWA-solutions of a setting without target constraints are the homomorphic images of the canonical solution that map back into it; they lie between the core and the canonical solution, and certain answers to unions of conjunctive queries are read off the core.

**Theorem (Libkin, 2006; Hernich, Libkin and Schweikardt, 2011).** Fix a data exchange setting $(\sigma, \tau, \Sigma)$ given by source-to-target dependencies (st-tgds) $\psi_i(\bar x_i, \bar z_i) \leftarrow \varphi_i(\bar x_i, \bar y_i)$ with $\psi_i$ a conjunction of target atoms. Source instances are finite and ground; target instances are finite, over constants and labelled nulls. Homomorphisms of target instances are the identity on constants and map nulls to nulls, as in the source's convention that a unary predicate marks the nulls; a valuation is a separate map from nulls to constants, and $\mathrm{Rep}(T) = \{ v(T) \mid v \text{ a valuation of the nulls of } T \}$. A *renaming* is an injective homomorphism, and $T$ is *contained in* $T'$ if $h(T) \subseteq T'$ for some renaming $h$; instances equal up to renaming are identified. For a source instance $S$, a *justification* is a quadruple $(i, \bar a, \bar b, k)$ with $S \models \varphi_i(\bar a, \bar b)$ and $k \le |\bar z_i|$. Each partition $\Pi$ of the justifications gives the *CWA-presolution* $T_\Pi(S)$: one null per block, with the atoms of $\psi_i(\bar a, \bar\nu)$ added for every witness. The finest partition gives the canonical solution $\mathrm{CanSol}(S)$, and $\mathrm{Core}(S)$ is its core. A *fact* is a formula $\exists \bar z\, \alpha(\bar a, \bar z)$ with $\bar a$ over constants and $\alpha$ a conjunction of target atoms. A CWA-presolution $T$ is a *CWA-solution* if every fact true in $T$ is true in $\mathrm{CanSol}(S)$.

1. A CWA-presolution $T$ is a CWA-solution if and only if there is a homomorphism $T \to \mathrm{CanSol}(S)$.
2. A target instance $T$ is a CWA-solution for $S$ if and only if (a) $T = h(\mathrm{CanSol}(S))$ for a homomorphism $h$, (b) there is a homomorphism $T \to \mathrm{CanSol}(S)$, and (c) $T$ contains $\mathrm{Core}(S)$ up to renaming. In particular $\mathrm{Core}(S)$ and $\mathrm{CanSol}(S)$ are CWA-solutions, the core is contained in every CWA-solution, every CWA-solution is a homomorphic image of the canonical solution, and $\mathrm{Rep}(\mathrm{Core}(S)) \subseteq \mathrm{Rep}(T) \subseteq \mathrm{Rep}(\mathrm{CanSol}(S))$ for every CWA-solution $T$.
3. For every union of conjunctive queries $Q$, the tuples $\bar c$ of constants such that $\bar c \in Q(K)$ for every CWA-solution $T$ and every $K \in \mathrm{Rep}(T)$ are exactly the null-free tuples of $Q(\mathrm{Core}(S))$, equivalently of $Q(\mathrm{CanSol}(S))$.
4. With target tgds and egds, under the CWA-solutions of Hernich, Libkin and Schweikardt (defined through justified chase derivations), whenever CWA-solutions exist the core of the universal solutions is the minimal CWA-solution, but there need not be a unique maximal CWA-solution.

## Expansion

Condition (b) cannot be dropped: a homomorphic image of the canonical solution is only a CWA-presolution. If separate rule firings produce $E(a, u)$ and $E(v, b)$ with distinct fresh nulls, identifying $u$ and $v$ gives a solution of the st-tgds in which the fact $\exists z\,(E(a, z) \wedge E(z, b))$ is true, though it is false in $\mathrm{CanSol}(S)$; this image is not a CWA-solution and admits no homomorphism back into $\mathrm{CanSol}(S)$. Part 1 holds because facts are preserved by homomorphisms, and conversely a presolution whose facts all hold in $\mathrm{CanSol}(S)$ maps into it. In part 2, every presolution is $h_\Pi(\mathrm{CanSol}(S))$ for the map sending each null to its block. Containment of the core uses a homomorphism $\mathrm{CanSol}(S) \to T$ composed with $T \to \mathrm{CanSol}(S)$ and minimality of the core. The core is not obtained as an arbitrary homomorphic image: it is a retract, so its facts are facts of $\mathrm{CanSol}(S)$. CWA-solutions need not be contained in $\mathrm{CanSol}(S)$: from the canonical solution $\{R(a, \bot_1, \bot_2), R(a, \bot_3, \bot_4)\}$, the instance $\{R(a, \bot_1, \bot'), R(a, \bot_3, \bot')\}$ is a CWA-solution.

For part 3, the inclusions of $\mathrm{Rep}$ sets give certain answers over all CWA-solutions equal to the certain answers on $\mathrm{CanSol}(S)$, and for monotone queries also to those on $\mathrm{Core}(S)$. For a union of conjunctive queries these are the null-free answers: such queries are preserved by valuations, which are homomorphisms fixing constants. Conversely, if $\bar c$ is not a null-free answer on the core, the valuation sending the core's nulls injectively to fresh constants, outside $S$, $Q$ and $\bar c$, gives an instance in $\mathrm{Rep}(\mathrm{Core}(S))$ isomorphic to the core over the constants of $\bar c$, where $\bar c$ is not an answer. A non-injective valuation could merge nulls and create spurious answers. Part 4 propagates justifications through the target dependencies, which allows incomparable maximal solutions.

Key unstated prerequisites needed before this node is ready for formalization:

- Justifications, CWA-presolutions $T_\Pi(S)$, the canonical solution, and the null-preserving homomorphism convention, kept separate from valuations.
- Facts as existential conjunctions over constants, their preservation by homomorphisms, and the back-homomorphism characterization of CWA-solutions.
- Cores as retracts, containment up to renaming, and the inclusions of $\mathrm{Rep}$ sets.
- Certain and naive answers of unions of conjunctive queries, and injective fresh-constant groundings.

## Depends on

- [The core of the universal solutions in data exchange](core-of-the-universal-solutions.md)
- [Data exchange: universal solutions and certain answers of UCQs](../dependencies-and-the-chase/data-exchange-universal-solutions-and-certain-answers-of-ucq.md)

## Proof depends on

- [The core of the universal solutions in data exchange](core-of-the-universal-solutions.md)
- [Data exchange: universal solutions and certain answers of UCQs](../dependencies-and-the-chase/data-exchange-universal-solutions-and-certain-answers-of-ucq.md)
- [Certain answers on universal solutions are the null-free answers on the core](certain-answers-on-universal-solutions-via-the-core.md)

## Sources

- L. Libkin, "Data exchange and incomplete information", Proceedings of the 25th ACM SIGMOD-SIGACT-SIGART Symposium on Principles of Database Systems (PODS 2006), pp. 60–69, [doi:10.1145/1142351.1142360](https://doi.org/10.1145/1142351.1142360); numbering follows the author copy [https://homepages.inf.ed.ac.uk/libkin/papers/pods06a.pdf](https://homepages.inf.ed.ac.uk/libkin/papers/pods06a.pdf) (§2 for homomorphisms, valuations, $\mathrm{Rep}$ and containment up to renaming; §3, Definition 3.1, Lemma 3.2 for part 1, Lemma 3.3 and Theorem 3.4 for part 2; Theorem 4.1 and Proposition 6.1 for part 3).
- A. Hernich, L. Libkin and N. Schweikardt, "Closed world data exchange", ACM Transactions on Database Systems 36(2) (2011), Article 14, [doi:10.1145/1966385.1966392](https://doi.org/10.1145/1966385.1966392) (CWA-solutions with target constraints and the minimality of the core, as stated in the abstract).

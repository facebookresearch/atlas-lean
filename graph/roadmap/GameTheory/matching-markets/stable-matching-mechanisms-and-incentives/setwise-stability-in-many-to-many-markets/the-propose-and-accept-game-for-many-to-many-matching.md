# The propose-and-accept game for many-to-many matching

In a [finite many-to-many matching market](../../many-to-many-stability/many-to-many-matching/definitions/market.md) with preferences $P$, the game $\Gamma(P)$ has two stages of complete information.

1. Every firm $f$ simultaneously proposes a set $\eta_f \subseteq W$ of workers.
2. After observing the profile $\eta = (\eta_f)_{f \in F}$, every worker $w$ simultaneously proposes a set $\xi_w(\eta) \subseteq F$ of firms.

The outcome is the matching in which $w$ and $f$ are matched exactly when $w \in \eta_f$ and $f \in \xi_w(\eta)$. A strategy of a worker gives a proposal for every profile $\eta$. Agents rank outcomes by their own sets of partners.

A strategy profile $(\eta^*, \xi^*)$ is a *subgame-perfect Nash equilibrium* if:

- at every profile $\eta$, every worker's set of partners $\xi^*_w(\eta) \cap \{f : w \in \eta_f\}$ is weakly preferred to every subset of the firms that proposed to $w$;
- every firm's set of partners at $(\eta^*, \xi^*)$ is weakly preferred to the set it obtains by any other proposal, the other firms keeping $\eta^*_{-f}$ and the workers responding by $\xi^*$.

## Depends on

- [Many-to-many matching market](../../many-to-many-stability/many-to-many-matching/definitions/market.md)
- [Many-to-many matching](../../many-to-many-stability/many-to-many-matching/definitions/matching.md)

## Proof depends on

None: a definition has no proof.

## Sources

- Federico Echenique and Jorge Oviedo, "A theory of stability in many-to-many matching markets", Theoretical Economics 1(2) (2006), 233–273, Section 7, the game $\Gamma(P)$ and its subgame-perfect equilibria. <http://econtheory.org/ojs/index.php/te/article/viewFile/2006233/614/23>

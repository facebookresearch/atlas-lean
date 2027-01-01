# Nocke-Whinston myopic consumer-surplus merger review

When potential Cournot mergers involve disjoint sets of firms, an antitrust authority that approves exactly those proposed mergers that do not lower consumer surplus in the current market structure maximizes consumer surplus over the whole merger process.

**Setting.** Homogeneous Cournot oligopoly with inverse demand $P$, $P'<0$ and $P'(Q)+QP''(Q)<0$, and constant marginal costs. A finite family of potential mergers $M_1,\dots,M_K$ has pairwise disjoint sets of participants; merger $M$ creates one firm with marginal cost $c_M$. Over time, mergers are proposed by their participants when profitable, in a possibly random order; the authority approves or blocks each proposal, and a blocked merger can be proposed again later. The theorem uses the paper's assumptions on when participants propose and on the profitability of mergers that do not lower consumer surplus. The authority's objective is final consumer surplus.

**Theorem (Nocke and Whinston 2010).** In this setting, the myopic policy that approves a proposed merger $M$ if and only if it does not reduce consumer surplus given the current market structure, which with current price $p$ means

$$
(p-c_M)_+\ge\sum_{i\in M}(p-c_i)_+,
$$

is dynamically optimal: no other approval policy yields higher expected final consumer surplus.

## Depends on

- [Cournot game with general demand](../oligopoly-and-product-differentiation/cournot-game-general-demand.md)

## Proof depends on

- [Farrell-Shapiro mergers raise price absent synergies](farrell-shapiro-merger-price.md)

## Expansion

- With constant marginal costs, the Farrell-Shapiro markup criterion reduces to the displayed inequality for a merger not to raise price.
- Approving a consumer-surplus-nondecreasing merger weakly lowers $p$, which relaxes the inequality for every other disjoint merger: such mergers are complements.
- A consumer-surplus-reducing merger raises $p$ and can only tighten others' conditions, so blocking it never forecloses beneficial later mergers.
- Under these proposal rules, an exchange argument over proposal histories shows no policy can beat the myopic rule.

## Sources

- Volker Nocke and Michael D. Whinston, Dynamic merger review, Journal of Political Economy 118(6) (2010), 1200-1251: [doi:10.1086/658161](https://doi.org/10.1086/658161)

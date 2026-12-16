# Green–Laffont–Holmström uniqueness of Groves mechanisms

Let $\Omega$ be a finite set of outcomes. Agent $i$ reports a valuation from a connected set $V_i\subseteq\mathbb R^\Omega$, and $b$ denotes the report profile. Suppose a direct quasilinear mechanism is dominant-strategy incentive compatible and chooses a reported-welfare maximizer $f(b)$ for every $b$. Then its payment for agent $i$ has the form $h_i(b_{-i})-\sum_{j\ne i}b_j(f(b))$, where $h_i$ depends only on the other agents' reports. This includes unrestricted valuation domains $V_i=\mathbb R^\Omega$ (the Green–Laffont case). Without connectedness, the conclusion can fail.

## Proof sketch

Fix agent $i$ and the other reports. By the taxation principle, each of two incentive-compatible payment rules for the same outcome rule assigns a fixed price to each outcome that can be selected. If two reports are within sup-norm distance $\varepsilon$, the incentive inequalities put both price differences between their selected outcomes in the same interval of length at most $2\varepsilon$. Thus the difference of the two payment rules is a continuous function of the report. It takes finitely many values because there are finitely many outcomes, so it is constant on the connected report domain. Taking one payment rule to be the Groves rule, which is incentive compatible by Vickrey–Clarke–Groves, gives the claimed form.

## Depends on

- [Groves payment](../vickrey-clarke-groves-mechanisms/groves-payment.md)
- [Social welfare](../vickrey-clarke-groves-mechanisms/welfare.md)
- [Dominant-strategy incentive compatibility](../revelation-principle/is-dominant-strategy-incentive-compatibl.md)

## Proof depends on

- [Vickrey–Clarke–Groves theorem](../vickrey-clarke-groves-mechanisms/is-incentive-compatible-groves.md)
- [Taxation principle](taxation-principle.md)

## Remarks

The source's claims beyond the statement above. The abstract of Holmström (1979) reports uniqueness for smoothly connected domains, including convex domains. For finitely many agents on convex domains, the Lean theorem `MathlibExt.GameTheory.MechanismDesign.GrovesUniqueness.exists_eq_sub_othersWelfare_of_convex` gives the Groves form without requiring the outcome set to be finite.

## Sources

- Bengt Holmström, "Groves' Scheme on Restricted Domains", Econometrica 47(5) (1979), 1137–1144, publisher abstract, <https://www.econometricsociety.org/publications/econometrica/1979/09/01/groves-scheme-restricted-domains>.
- Noam Nisan, "Introduction to Mechanism Design (for Computer Scientists)", Algorithmic Game Theory, Cambridge University Press, 2007, Chapter 9: Proposition 9.27, Theorem 9.37 with the remark and corollary (i) after its proof, and Section 9.8.
- Lean theorem `exists_eq_sub_othersWelfare_of_convex` in `MathlibExt/GameTheory/MechanismDesign/GrovesUniqueness.lean`, <https://github.com/facebookresearch/atlas-lean/blob/42bcbae4f780c6d17b59e8d0525bceea17381abc/MathlibExt/GameTheory/MechanismDesign/GrovesUniqueness.lean#L386-L395>.

# Green–Laffont–Holmström uniqueness of Groves mechanisms

Let finitely many agents $i$ report valuations from domains $V_i\subseteq\mathbb R^\Omega$, where $\Omega$ is a finite set of outcomes and each $V_i$ is preconnected (connected or empty) in the usual topology of $\mathbb R^\Omega$; $b$ denotes the report profile. Suppose a direct mechanism with quasilinear utilities chooses the outcome $f(b)$ and charges agent $i$ the payment $p_i(b)$, that $f(b)$ maximizes the reported welfare $\sum_i b_i(\omega)$ over the outcomes $\omega\in\Omega$ for every $b$, and that the mechanism is dominant-strategy incentive compatible. Then its payments are Groves payments: there are terms $h_i(b)$, each unchanged when agent $i$ alone changes its report, with $p_i(b)=h_i(b)-\sum_{j\ne i}b_j(f(b))$ for every profile $b$ and agent $i$. This includes unrestricted valuation domains $V_i=\mathbb R^\Omega$ (the Green–Laffont case). Without connectedness, the conclusion can fail.

## Proof sketch

Fix agent $i$ and the other reports. By the taxation principle, each of two incentive-compatible payment rules for the same outcome rule assigns a fixed price to each outcome that can be selected. If two reports are within sup-norm distance $\varepsilon$, the incentive inequalities put both price differences between their selected outcomes in the same interval of length at most $2\varepsilon$. Thus the difference of the two payment rules is a continuous function of the report. It takes finitely many values because there are finitely many outcomes, so it is constant on the preconnected report domain. Taking one payment rule to be the Groves rule, which is incentive compatible by Vickrey–Clarke–Groves, gives the claimed form.

## Remarks

The source's claims beyond the statement above. The abstract of Holmström (1979) reports uniqueness for smoothly connected domains, including convex domains. For finitely many agents on convex domains, the Lean theorem `MathlibExt.GameTheory.MechanismDesign.GrovesUniqueness.exists_eq_sub_othersWelfare_of_convex` gives the Groves form without requiring the outcome set to be finite.

## Sources

- Bengt Holmström, "Groves' Scheme on Restricted Domains", Econometrica 47(5) (1979), 1137–1144, publisher abstract, <https://www.econometricsociety.org/publications/econometrica/1979/09/01/groves-scheme-restricted-domains>.
- Noam Nisan, "Introduction to Mechanism Design (for Computer Scientists)", Algorithmic Game Theory, Cambridge University Press, 2007, Chapter 9: Proposition 9.27, Theorem 9.37 with the remark and corollary (i) after its proof, and Section 9.8.
- Lean theorem `exists_eq_sub_othersWelfare_of_convex` in `MathlibExt/GameTheory/MechanismDesign/GrovesUniqueness.lean`, <https://github.com/facebookresearch/atlas-lean/blob/42bcbae4f780c6d17b59e8d0525bceea17381abc/MathlibExt/GameTheory/MechanismDesign/GrovesUniqueness.lean#L386-L395>.

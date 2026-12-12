# Zero-recovery valuation is monotone in equity and obligations

Let $k \ge 0$ and $\tilde J \in [0, 1]$, and for real $E$ and $\bar L$ put

$$
h(E, \bar L) = \mathbf{1}_{\{E \ge k \bar L\}} + \tilde J \, \mathbf{1}_{\{E < k \bar L\}} ,
$$

the payment fraction that the zero-recovery valuation function $\mathbb{V}^{\text{zero}; \tilde J}(y)$ $= \mathbf{1}_{\{y \ge 1 + k\}}$ $+ \tilde J \, \mathbf{1}_{\{y < 1 + k\}}$ of [special valuation functions](special-valuation-functions.md) assigns to a node with equity $E$ and total obligations $\bar L > 0$, since $(E + \bar L)/\bar L \ge 1 + k$ if and only if $E \ge k \bar L$.

**Theorem.** If $E' \ge E$ and $\bar L' \le \bar L$, then $h(E', \bar L') \ge h(E, \bar L)$.

*Proof.* If $\tilde J = 1$, both sides equal $1$. Let $\tilde J < 1$. If $h(E', \bar L') = 1$, the claim holds since $h \le 1$. Otherwise $h(E', \bar L') = \tilde J$ and $E' < k \bar L'$, so $E \le E' < k \bar L' \le k \bar L$ (as $k \ge 0$) and $h(E, \bar L) = \tilde J$. $\square$

## Depends on

- [Special valuation functions](special-valuation-functions.md): the zero-recovery valuation function.

## Proof depends on

- The page states and checks every step.

## Sources

- L. A. M. Veraart, “When does portfolio compression reduce systemic risk?”, *Mathematical Finance* 32(3) (2022), 727–778, <https://doi.org/10.1111/mafi.12346>; published open-access version in the LSE repository: <https://researchonline.lse.ac.uk/id/eprint/113638/3/Mathematical_Finance_2022_Veraart_When_does_portfolio_compression_reduce_systemic_risk.pdf>: Appendix B, Lemma B.5 and its proof, used in the proof of Proposition 4.12; Remark 3.7, (19).

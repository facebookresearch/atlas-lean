# The $p^\infty$-Selmer exact sequence of an elliptic curve over $\mathbb{Q}$

Let $E$ be an elliptic curve over $\mathbb{Q}$ and $p$ a prime. The $p^\infty$-Selmer group of $E$ is

$$\operatorname{Sel}_{p^\infty}(E/\mathbb{Q}) = \ker\Bigl(H^1(\mathbb{Q}, E[p^\infty]) \to \prod_v \frac{H^1(\mathbb{Q}_v, E[p^\infty])}{E(\mathbb{Q}_v) \otimes \mathbb{Q}_p/\mathbb{Z}_p}\Bigr),$$

where $v$ runs over the places of $\mathbb{Q}$. There is an exact sequence

$$0 \to E(\mathbb{Q}) \otimes_{\mathbb{Z}} \mathbb{Q}_p/\mathbb{Z}_p \to \operatorname{Sel}_{p^\infty}(E/\mathbb{Q}) \to \text{Ш}(E/\mathbb{Q})[p^\infty] \to 0.$$

This is the sequence as presented, as an established fact, by Kim (§1, p. 1, "the fundamental exact sequence", with the
definition of the Selmer group above) and by Burungale and Tian (§1.0.1, p. 1).

## Depends on

- [Selmer Group](../selmer-group.md), for the Selmer group of an elliptic curve
- [Kummer Map Selmer](../kummer-map-selmer.md), for the Kummer map into the Selmer group
- [Selmer To Sha](../selmer-to-sha.md), for the map from the Selmer group to the Shafarevich–Tate group
- [Range selmer To Sha](../range-selmer-to-sha.md), for its image
- [The Shafarevich–Tate group of an elliptic curve over a number field](../../../../NumberTheory/arithmetic-geometry/cassels-tate-pairing/elliptic-tate-shafarevich.md), for $\text{Ш}(E/\mathbb{Q})$
- [Mordell–Weil rank of an elliptic curve](../../../../NumberTheory/arithmetic-geometry/mordell-weil-rank-of-an-elliptic-curve.md), for $E(\mathbb{Q})$

## Remarks

For the sequence at a finite level $m$, see [The Selmer exact sequence](../../../../NumberTheory/arithmetic-geometry/cassels-tate-pairing/selmer-and-shafarevich-tate-groups/selmer-exact-sequence.md).

**Unrefereed claims.** [OpenAI's unrefereed preprint (2026)](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-pointwise-2-converse-for-elliptic-curves-with-rational-two-torsion-October-7-2026/paper.pdf) claims that if $E/\mathbb{Q}$ has a rational point of order $2$ and its $2^\infty$-Selmer group has $\mathbb{Z}_2$-corank $s_2 \in \{0, 1\}$, then $\operatorname{ord}_{s=1} L(E, s) = \operatorname{rank} E(\mathbb{Q}) = s_2$ and $\text{Ш}(E/\mathbb{Q})$ is finite.

## Sources

- Chan-Ho Kim, "On the soft $p$-converse to a theorem of Gross–Zagier and Kolyvagin", Mathematische Annalen 387
  (2023), 1961–1968; arXiv version read, <https://arxiv.org/abs/2109.12344v3>, not confirmed against the published
  text: §1, p. 1.
- Ashay A. Burungale and Ye Tian, "A rank zero $p$-converse to a theorem of Gross–Zagier, Kolyvagin and Rubin",
  Annals of Mathematics 203(1) (2026), 1–13; arXiv version read, <https://arxiv.org/abs/2506.03465v1>, not confirmed
  against the published text: §1.0.1, p. 1.

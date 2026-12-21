# The volume Bergman kernel is bounded on compact products

**Lemma (Lebl, §5.2, proof of Proposition 5.2.5, p. 164).** Let $U\subseteq\mathbb C^n$ be a domain with volume Bergman kernel $K_U$, and let $E\subseteq U$ be compact. Then there is a finite constant $M_E$ such that

$$
|K_U(z,\bar w)|\le M_E\qquad\text{for all }z,w\in E.
$$

Here $\bar w$ denotes coordinatewise conjugation, so the bound is on $E\times E^*$, where $E^*=\{\bar w:w\in E\}$.

## Depends on

- [The volume Bergman kernel and the conjugate domain](kernel-convention.md)

## Proof depends on

- [The Bergman norm controls the supremum on every compact subset](compact-evaluation-bound.md): the estimate on $E$ bounds the norms of all the evaluation functionals at points of $E$, hence also the norms of their Hilbert-space representers.
- [The Bergman kernel represents interior evaluation by a volume integral](kernel-reproducing-evaluation.md): evaluating one representer against the other gives $|K_U(z,\bar w)|=|\langle k_z,k_w\rangle|$, where $k_a$ represents evaluation at $a\in U$. Cauchy–Schwarz bounds this by the product of the two representer norms.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §5.2, Lemma 5.2.1 (p. 161); equation (5.1), Proposition 5.2.2, its proof, and the following observation on joint holomorphy (p. 162); the proof of Proposition 5.2.5 (p. 164). See also §1.1, Definition 1.1.2, p. 14.

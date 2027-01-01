# Undecidability of Berger properties of group SFTs

Let $G$ be a finitely generated group with a fixed finite symmetric generating set $S$, and suppose that the domino problem of $G$ is undecidable, as it is for $\mathbb{Z}^d$ with $d \ge 2$. A Berger property is a conjugacy-invariant property $P$ of $G$-subshifts of finite type, the empty subshift included, for which there are two $G$-SFTs $X_+$ and $X_-$ such that $P(X_+)$ holds, $P(Y)$ fails for every $G$-SFT $Y$ with a factor map $Y \to X_-$, and there is a morphism $X_+ \to X_-$ (continuous and commuting with the shifts, not necessarily surjective); $X_+$ may be empty. Then every Berger property $P$ is undecidable from presentations: no algorithm, given any SFT presentation over $S$, including presentations of the empty subshift, always halts and answers correctly whether the presented subshift satisfies $P$.

## Idea

Carrasco-Vargas named Berger properties by analogy with Markov properties of finitely presented groups in the Adian–Rabin theorem. Transitivity and minimality are examples. In contrast, having a fixed point is a nontrivial dynamical property that can be decided from SFT presentations.

## Statements

- [Undecidability of Berger properties when the domino problem is undecidable](berger-property-undecidability.md)
- [Berger properties of group SFTs](berger-property.md) (the definition the main statement quantifies over)
- [Dynamical properties of group SFTs](sft-dynamical-property.md)
- [Undecidability criteria for SFT properties preserved by factors or extensions](sft-factor-extension-undecidability.md) (a corollary of the main statement for nontrivial properties preserved by factor maps or by extensions)
- [Computing an SFT presentation for a direct product](sft-product-presentation.md) (used in the proof of the main statement)
- [Computing an SFT presentation for a disjoint union](sft-disjoint-union-presentation.md) (used in the proof of the main statement)
- [Having a fixed point is decidable from an SFT presentation](sft-fixed-point-decidable.md) (shows that not every nontrivial dynamical property is undecidable)

## Sources

- Nicanor Carrasco-Vargas, [*On a Rice theorem for dynamical properties of SFTs on groups*](https://arxiv.org/pdf/2401.10347v3), *Archiv der Mathematik* 124 (2025), no. 6, 591–603; read in arXiv:2401.10347v3, §1, p. 2, §2, pp. 3–4, Proposition 3.1, p. 4, the paragraph before Definition 3.5, Definition 3.5 and Theorem 3.6, p. 5, and Examples 3.10–3.11, p. 6.

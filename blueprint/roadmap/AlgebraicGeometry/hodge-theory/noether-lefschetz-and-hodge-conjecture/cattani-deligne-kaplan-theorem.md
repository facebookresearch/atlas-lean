# Cattani–Deligne–Kaplan theorem on algebraicity of Hodge loci

For any polarized variation of integral Hodge structure of even weight $2p$ over a smooth quasi-projective complex algebraic variety $S$, every irreducible component of the Hodge locus is a closed algebraic subvariety of $S$.

Let $S$ be a smooth connected quasi-projective complex algebraic variety, and let $(\mathbb{V}_{\mathbb{Z}}, \mathcal{F}^\bullet, Q)$ be a polarized variation of integral Hodge structure of even weight $2p$ ($p \ge 0$) on $S$. On any fiber $s \in S$, the Weil operator $C$ acts as $i^{p-p} = 1$ on $\mathcal{H}^{p,p}_s$, so every non-torsion Hodge class $\lambda \in \mathbb{V}_{\mathbb{Z}, s} \cap \mathcal{F}^p \mathcal{V}_s$ has strictly positive Hodge norm squared $Q(C\lambda, \lambda) = Q(\lambda, \lambda) > 0$. For any real bound $K > 0$, define the bounded-norm Hodge locus

$$\mathrm{HL}(\mathbb{V}, K) = \bigl\{s \in S : \exists\, \lambda \in \mathbb{V}_{\mathbb{Z}, s} \cap \mathcal{F}^p \mathcal{V}_s \text{ with } 0 < Q(\lambda, \lambda) \le K\bigr\}.$$

**Theorem (Cattani–Deligne–Kaplan 1995, Theorem 1.1).**

1. For every $K > 0$, $\mathrm{HL}(\mathbb{V}, K)$ is a closed algebraic subvariety of $S$ (with finitely many irreducible components).
2. In particular, every local analytic branch $S_\lambda$ of the Hodge locus $\mathrm{HL}(\mathbb{V})$ extends to a closed algebraic subvariety of $S$; the total Hodge locus $\mathrm{HL}(\mathbb{V})$ is a countable union of closed algebraic subvarieties of $S$.

This theorem provides major unconditional evidence for the Hodge conjecture: if every rational Hodge class on the fibers of a smooth projective family $f : \mathcal{X} \to S$ were algebraic, then the Hilbert / Chow scheme of relative cycles would immediately force each bounded Hodge locus to be algebraic; Cattani–Deligne–Kaplan proves this algebraicity purely from Hodge theory without assuming the Hodge conjecture.

## Expansion

A full expansion should decompose the Cattani–Deligne–Kaplan proof (or the o-minimal proof of Bakker–Klingler–Tsimerman 2020) into:

- Reduction to proving that the closure of a bounded-norm Hodge locus $T_K(\mathbb{V})$ in a smooth compactification $\bar S$ with simple normal crossing boundary $D = \bar S \setminus S$ is an analytic subset of $\bar S$ (then Chow's theorem / GAGA gives algebraicity).
- Multivariable $\mathrm{SL}_2$-orbit theorem of Cattani–Kaplan–Schmid (1986) on polydisks $(\Delta^*)^r \times \Delta^s$ near the boundary $D$, yielding uniform asymptotic Hodge norm estimates on Siegel sectors.
- Finiteness of integral monodromy-orbit types of Hodge classes of bounded norm $Q(\lambda, \lambda) \le K$ near $D$ and analyticity of the closure via Remmert–Stein / Grauert–Remmert extension (Cattani–Deligne–Kaplan 1995, §2–§4).

## Depends on

- [Hodge locus of a variation of Hodge structure](hodge-locus-of-a-variation-of-hodge-structure.md)
- [Schmid's $\mathrm{SL}_2$-orbit theorem and limiting mixed Hodge structure](../variations-of-hodge-structure/schmid-sl2-orbit-theorem.md)
- [Schmid's nilpotent orbit theorem](../variations-of-hodge-structure/schmid-nilpotent-orbit-theorem.md)

## Proof depends on

- [Hodge locus of a variation of Hodge structure](hodge-locus-of-a-variation-of-hodge-structure.md)
- [Schmid's $\mathrm{SL}_2$-orbit theorem and limiting mixed Hodge structure](../variations-of-hodge-structure/schmid-sl2-orbit-theorem.md)
- [Schmid's nilpotent orbit theorem](../variations-of-hodge-structure/schmid-nilpotent-orbit-theorem.md)

## Sources

- E. Cattani, P. Deligne, and A. Kaplan, *On the locus of Hodge classes*, [J. Amer. Math. Soc. 8 (1995), 483–506](https://doi.org/10.1090/S0894-0347-1995-1273413-2), Theorem 1.1 and Theorem 1.3.
- B. Bakker, B. Klingler, and J. Tsimerman, *Tame topology of arithmetic quotients and algebraicity of Hodge loci*, [J. Amer. Math. Soc. 33 (2020), 917–939](https://doi.org/10.1090/jams/952), Theorem 1.4.
- J. Carlson, S. Müller-Stach, and C. Peters, [*Period Mappings and Period Domains*](https://doi.org/10.1017/9781316995846), 2nd ed., Cambridge University Press, 2017, §15.3, Theorem 15.3.1.

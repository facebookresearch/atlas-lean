# Which part of a system can wander?

Let $T$ be an invertible, bimeasurable transformation preserving a $\sigma$-finite measure $\mu$ on $X$. A set can be visited once without ever being visited again. Up to null sets there is a unique decomposition into an invariant conservative part and an invariant completely dissipative part. The latter is the union, modulo null sets, of all integer translates of a single wandering set. No ergodicity assumption is needed.

## Expansion

- A measurable $W$ is *wandering* if $\mu(W\cap T^nW)=0$ for every $n\ge1$; its translates at all integer times are then pairwise disjoint modulo null sets. For any measurable $A$, the subset of $A$ with no positive return is wandering. A point starting in $A$ that visits it only finitely often has a last visit in that subset. Consequently, every wandering set is null exactly when almost every point of every fixed measurable $A$ returns to $A$ infinitely often. This is conservativity, not ergodicity.
- An invariant measurable part $D$ is *completely dissipative* if it is covered, modulo null sets, by countably many wandering subsets. Equivalently, $D$ is the two-sided saturation of a **single** wandering set: $D=\bigcup_{n\in\mathbb Z} T^n W$ modulo null sets. From each set in a countable wandering cover remove the saturations of its predecessors. The remaining pieces have disjoint saturations, and their union is wandering. Conversely, each translate of a wandering base is wandering.
- There exist disjoint invariant measurable parts $C,D$ covering $X$, conservative on $C$ and completely dissipative on $D$. Choose a finite measure $\nu$ with the same null sets as $\mu$ by reweighting a countable partition into sets of finite measure; $\nu$ need not be invariant. Choose wandering bases whose saturations approach the supremum of $\nu$-masses of such saturations. Their union of saturations, by the preceding construction, itself has a wandering base, and attains the supremum. A wandering set of positive measure in its complement would enlarge it. The two parts are unique modulo null sets: a conservative invariant part meets any wandering base, and hence its saturation, in a null set.
- If $W$ generates the dissipative part and $B$ has finite measure, then $\int_W\sum_{n\in\mathbb Z}1_B(T^nw)\,d\mu(w)=\mu(B\cap D)$. The equality counts the disjoint levels and uses invariance of $\mu$. Thus for each such $B$, almost every orbit starting in $D$ visits $B$ only finitely often in both time directions combined. The null exceptional set may depend on $B$.
- Doubling on $(0,\infty)$ preserves the nonatomic measure $dx/x$ and is completely dissipative: the sets $2^n[1,2)$, $n\in\mathbb Z$, partition the half-line. It has no **nonzero** finite invariant measure, since all these sets would have the same mass and together exhaust the space. This example excludes the fixed point $0$.

## Depends on

- [The positive return clock and recurrence within the section](return-clock-and-section-law.md)
- [Invariance as equality with the preimage](../ergodic-theorems-and-averages/birkhoff-ergodic-theorem/is-invariant-set.md)
- [What it means for a measure to be σ-finite](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/sigma-finite.md)

## Proof depends on

- [Countable additivity on disjoint measurable sets](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)

## Sources

- [Frédéric Paulin, *Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), preliminary 2026–27 version, §1.1, pp.31–32 (wandering and transient sets, last visits); E.5, pp.34–35 (existence and uniqueness of the decomposition). The exercise uses a countable wandering cover; its hint refers elsewhere for the decomposition proof.
- V. A. Kaimanovich, [*Hopf decomposition and horospheric limit sets*, §§1.C–D](https://www.acadsci.fi/mathematica/Vol35/vol35pp335-350.pdf#page=6), *Annales Academiæ Scientiarum Fennicæ Mathematica* **35** (2010), Proposition 7, Remark 8, Definition 13 and Theorem 14(i), pp. 340–342. The dissipative part is the saturation of one wandering set; for a single invertible transformation the translates are indexed by the integers. The paper states its group decomposition on a Lebesgue space; Remark 8 points to a proof of maximal wandering-set existence without that restriction. The countable-cover construction above explains the single-set form in the present setting.
- [Yves Benoist and Frédéric Paulin, *Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf#page=15), E.2.4, p. 15, for finite versus σ-finite invariant measures under dilation.

# Separated times and Bernoulli blocks

Both the one-sided and the two-sided iid shift are mixing at order two for every letter probability space. For a finite or countably infinite discrete alphabet with any probability law, both shifts are mixing at every finite order. The basic observation is exact: events that read disjoint finite blocks of coordinates are mutually independent (a product-measure calculation). Approximation by the finite-coordinate algebra turns this identity into a limit for measurable events. On an independent product of two systems already mixing at order $k$, the analogous test uses rectangle indicators.

Fix $k\ge2$. Start with measurable, probability-preserving maps in discrete time; the real layouts for flows are described below. For fixed $f_1,\ldots,f_k\in L^k(\mu;\mathbb R)$ and natural times $0\le t_1<\cdots<t_k$, write

$$
D_{\mathbf t}(f_1,\ldots,f_k)=\int\prod_{i=1}^k(f_i\circ T^{t_i})\,d\mu-\prod_{i=1}^k\int f_i\,d\mu .
$$

Order $k$ means that this tends to zero on indicators of measurable sets as the **smallest successive gap** tends to infinity. The gaps need not be equal. A common initial time can be removed by invariance, even when $T$ has no inverse. The gap convention is also used in [the multiple-mixing problem for a single map](../mixing-of-every-finite-order.md); the argument here uses independence or assumes order $k$ on its inputs. It does not deduce order three from ordinary mixing.

## Expansion

- Prove that order $k$ holds as soon as $D_{\mathbf t}(f_1,\ldots,f_k)\to0$ as the smallest successive gap tends to infinity for all $f_1,\ldots,f_k$ in a subset of $L^k(\mu)$ whose linear span is dense (Paulin, 2026–27, solution of Exercise E.26).
- Prove that if $T$ is mixing of order $k$ and $p\colon(X,\mu,T)\to(Y,\nu,S)$ is a [measurable](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md) map with $p_*\mu=\nu$ and $p\circ T=S\circ p$ [almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md), then $S$ is mixing of order $k$ (Paulin, 2026–27, solution of Exercise E.25).
- Prove that the two-sided iid shift over every letter probability space is mixing (stated without proof in Paulin, 2026–27, proof of Proposition 3.2).
- Prove that on the one-sided shift over a countable discrete alphabet with the product law, cylinders $A_1,\ldots,A_k$ and times $t_1,\ldots,t_k$ for which the translated coordinate blocks of the $A_i$ are pairwise disjoint satisfy $\mu(\bigcap_i\sigma^{-t_i}A_i)=\prod_i\mu(A_i)$ (Paulin, 2026–27, solution of Exercise E.26).
- Prove that on the two-sided shift over a countable discrete alphabet with the product law, cylinders whose translated coordinate blocks are pairwise disjoint satisfy the same product formula for the measure of their intersection (stated without proof in Paulin, 2026–27, solution of Exercise E.26).
- Prove that a shift with a product law is mixing of order $k$ when the defining convergence holds whenever all $k$ sets are cylinders (used without proof in Paulin, 2026–27, solution of Exercise E.26).
- Prove that for measurable rectangles $A_i\times A_i'$ in the product of $(X,\mu,T)$ and $(X',\mu',T')$, the measure of $\bigcap_i(T\times T')^{-t_i}(A_i\times A_i')$ equals $\mu(\bigcap_iT^{-t_i}A_i)\,\mu'(\bigcap_iT'^{-t_i}A_i')$ (Paulin, 2026–27, solution of Exercise E.27).
- Prove that a product system is mixing of order $k$ when the defining convergence holds whenever all $k$ sets are measurable rectangles (used without proof in Paulin, 2026–27, solution of Exercise E.27).
- Define a jointly measurable flow $(T_t)_{t\in\mathbb R}$ preserving $\mu$ to be mixing of order $k$ when $\mu(\bigcap_iT_{t_i}^{-1}A_i)-\prod_i\mu(A_i)\to0$ for all measurable $A_1,\ldots,A_k$ as the smallest successive gap of real times $0\le t_1<\cdots<t_k$ tends to infinity (Paulin, 2026–27, Exercise E.26).
- Prove that a measured factor of a flow mixing of order $k$ is mixing of order $k$ (stated without proof in Paulin, 2026–27, solution of Exercise E.25).
- Prove that the product of two flows mixing of order $k$ is mixing of order $k$ (stated without proof in Paulin, 2026–27, solution of Exercise E.27).

## Depends on

- [Law under pushforward](../../../../Probability/foundations/probability-measures/probability-measure-map.md) for the measured factor.
- [Strong mixing](../is-mixing.md) is the two-event case.
- [The space of $L^p$ classes](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md) for the $k$-input test.
- [One-sided shift](../shift.md) and [two-sided shift](../two-sided-shift.md) for the two iid models.

## Proof depends on

- [Hölder's integral inequality](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md) applied to the absolute values, and [density of simple functions](../../../../MeasureTheory/lp-spaces/density-of-simple-functions-in-lp/lp-simple-functions-dense.md).
- [Almost-everywhere semiconjugacy passes to iterates](../../kolmogorov-sinai-entropy/iterate-comp-ae-eq.md) for the identity at every chosen time.
- [The shift preserves the product probability](../measure-preserving-shift.md) in the one-sided model; on either index set the translated finite-coordinate marginals have the same law and determine the measure.
- [Independent π-systems generate independent sigma-algebras](../../../../Probability/foundations/independent-events-and-random-variables/pi-systems-and-independence/i-indep.md) for the disjoint coordinate blocks. The [one-sided cylinder and far-future identity](../measure-cylinder-inter-preimage-iterate.md) is its two-block shift application.
- [Bernoulli shifts are mixing](../is-mixing-shift.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)

## Sources

- Frédéric Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), preliminary M2 course, 2026–27, §3.1, Propositions 3.1–3.2, pp. 80–83; E.25, E.26(1–2) and E.27(1–2), pp. 91–92; solutions pp. 95–98 and 99. The three-event computation illustrates the block criterion. Proposition 3.2 gives ordinary mixing for both shifts with an arbitrary letter probability space (p. 83). E.26(2) gives mixing of every finite order for both shifts on a **countable discrete** alphabet (p. 92); its calculation with separated words is on pp. 97–98. The finite-block identity in item 3 is a product-measure calculation, not a broader attribution to E.26. The sources compute it for cylinders: the proof of Proposition 3.2, p. 83, for two blocks, and the solution of E.26(2), pp. 97–98, for $k$ words.
- Frédéric Paulin, [*Introduction aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_SysDynM2.pdf), preliminary M2 course, 2022–23, E.14–16, pp. 60–61 and solutions pp. 63–67. The exercises include real-time layouts; their worked examples of Bernoulli systems use discrete shifts.
- Université Paris-Saclay, M2 AAG et MdA, *TD 3*, 2024–25, [French](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD3_TheoErg2024.pdf) and [English](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD3_TheoErg2024_en.pdf), exercises 1 and 2(1–2), p. 1. The sheets use a finite alphabet; E.26 treats countable alphabets.
- Yves Benoist and Frédéric Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf), §6.4, Proposition 6.15, pp. 53–54; E.6.30 p. 54 (the independent square), E.6.33(1) p. 55 and its finite-symbol calculation pp. 57–58. The solution of E.6.33(1), p. 57, computes the block identity for $k$ cylinders over a finite alphabet.
- F. Paulin, *Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*, M2 notes, preliminary version, PDF dated 27 November 2026 (sha256 d648c5ba3222a3a83c709e99597c90722e4d0eeb8664133e7acf1324efe6c6a2), pp. 83 and 91–99.

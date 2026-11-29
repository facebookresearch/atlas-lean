# Separated times and Bernoulli blocks

On an iid shift, a fixed finite collection of observations eventually reads disjoint blocks of symbols. At that point their joint probability is exactly the product of their probabilities. Passing to measurable events gives a limit instead of eventual equality. The same distinction between a generating family and general events explains why two systems that already mix at order $k$ retain that order under the independent product.

Fix $k\ge2$. Use measurable, probability-preserving maps in discrete time. For fixed $f_1,\ldots,f_k\in L^k(\mu;\mathbb R)$ and natural times $0\le t_1<\cdots<t_k$, write

$$
D_{\mathbf t}(f_1,\ldots,f_k)=\int\prod_{i=1}^k(f_i\circ T^{t_i})\,d\mu-\prod_{i=1}^k\int f_i\,d\mu .
$$

Order $k$ means that this tends to zero on indicators of measurable sets as the **smallest successive gap** tends to infinity. The gaps need not be equal. A common initial time can be removed by invariance, even when $T$ has no inverse. The gap convention is also used in [the multiple-mixing problem for a single map](../mixing-of-every-finite-order.md); the argument here uses independence or assumes order $k$ on its inputs. It does not deduce order three from ordinary mixing.

## Expansion

1. **A dense test for separated times.** Order $k$ is equivalent to $D_{\mathbf t}\to0$ on all $L^k$ tuples, and it suffices to test tuples from any one family with dense linear span in $L^k$. Indeed $D_{\mathbf t}$ is multilinear with $|D_{\mathbf t}|\le 2\prod_i\|f_i\|_k$ by iterated Hölder, invariance, and $\|f_i\|_1\le\|f_i\|_k$. Change one input at a time: its approximation error appears in this bound in place of its norm, independently of the gaps. Indicators span the simple functions; conversely they are themselves $L^k$ tests. Mere $L^2$ integrability of each input is not the Hölder hypothesis when $k>2$.
2. **Descent to a measured factor.** Suppose $p:X\to Y$ pushes $\mu$ to $\nu$, is measurable, and intertwines $T$ and $S$ almost everywhere. Every $k$-event joint probability downstairs equals that upstairs on the inverse images, at the very same times. Intersect the finitely many pullback identities for the iterates. Thus mixing of any given order descends, and so does mixing of all finite orders if it holds upstairs. No estimate in a test norm is needed.
3. **Joint block identity on both shifts.** Let $A$ be a countable discrete alphabet, $p$ any probability on it, and $J=\mathbb N$ or $\mathbb Z$. On $(A^J,p^J)$ let $(\sigma x)_j=x_{j+1}$. For fixed events $C_i$ depending on finite $F_i\subset J$, the event $(\sigma^{t_i})^{-1}C_i$ reads $F_i+t_i$. If these translates are pairwise disjoint, the joint probability is $\prod_i p^J(C_i)$, by **mutual** independence of the coordinate blocks and stationarity. If all $F_i$ lie in $[a,b]$, gaps greater than $b-a$ suffice; $a$ may be negative in the bilateral model. Empty supports and zero-probability words require no division.
4. **A three-event check.** For fair binary symbols, take $C_1=C_2=\{x_2=1\}$ and $C_3=\{x_0=x_1\}$. At times $(0,1,2)$ the observations ask whether $x_2=1$, $x_3=1$, and $x_2=x_3$. Each pair has joint mass $1/4$, but their intersection also has mass $1/4$, not $1/8$. At times $(0,m,2m)$ for $m\ge3$, the same tests read three disjoint blocks and their intersection has mass $1/8$. This calculation works on either index set; pair information alone misses the overlap in the triple.
5. **Mixing of every finite order for iid shifts.** The finite-coordinate events form an algebra generating the product sigma-algebra. Every measurable event can be approximated in symmetric-difference probability by that algebra: the approximable events are closed under complements and finite unions, and continuity from below reduces a countable union to a finite one. Consequently cylinder indicators span a dense subspace of $L^k$. Apply the joint block identity and the dense test for each fixed $k$ to obtain the limit for arbitrary $L^k$ observables in both shifts. Eventual equality was for fixed blocks, not arbitrary measurable tests.
6. **Stability under the independent product.** Let $T,S$ each mix at order $k$ for probabilities $\mu,\nu$. For a tuple of rectangles $A_i\times B_i$, the joint mass at any layout in $(X\times Y,\mu\otimes\nu,T\times S)$ factors as the joint mass for the $A_i$ times that for the $B_i$. Each factor tends to its product of marginals. Rectangle indicators span the indicators of finite disjoint unions of rectangles; the resulting algebra approximates every product-measurable event in measure. Replacing the $i$-th event by an approximant changes the joint mass by at most its symmetric-difference mass, uniformly in the times by invariance, and changes the product of marginals by at most the same amount. Summing the errors proves order $k$ on the whole product. Taking $k=2$ gives ordinary mixing; applying the argument for each $k$ gives all orders when both inputs have all orders. The factorisation uses the product law, not merely an invariant coupling with those marginals.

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

## Sources

- Frédéric Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), preliminary M2 course, 2026–27, §3.1, Propositions 3.1–3.2, pp. 80–83; E.25, E.26(1–2) and E.27(1–2), pp. 91–92; solutions pp. 95–98 and 99. The three-event computation illustrates the block criterion.
- Université Paris-Saclay, M2 AAG et MdA, *TD 3*, 2024–25, [French](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD3_TheoErg2024.pdf) and [English](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD3_TheoErg2024_en.pdf), exercises 1 and 2(1–2), p. 1. The sheets use a finite alphabet; E.26 treats countable alphabets.
- Yves Benoist and Frédéric Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf), §6.4, Proposition 6.15, pp. 53–54; E.6.30 p. 54 (the independent square), E.6.33(1) p. 55 and its finite-symbol calculation pp. 57–58.

# Counting information between successive visits

Let $T$ preserve a probability $\mu$ and let $A$ have measure $a>0$. Write $S(x)=T^{r(x)}x$ on $A$, where $r(x)$ is the first positive return time; set $S(x)=x$ on the null set of nonreturners. A unit of time for $S$ is one visit, not one step of $T$. Abramov's formula converts between the two units when almost every orbit visits $A$. Use the induced probability $\mu_A(B)=\mu(B\cap A)/a$ and natural logarithms throughout.

## Expansion

- For an automorphism of a Lebesgue probability space and a sweeping section $A$, identify the event that the preceding gap equals $j$ with $S(\{x\in A:r(x)=j\})$ modulo null sets, for each integer $j\ge 1$. Show that these events together with $A^c$ give a countable partition of finite entropy. Preservation of $\mu_A$ gives the preceding gap the same law as $r$ under $\mu_A$. Kac’s mean-return page gives mean $1/a$ in the invertible ergodic case; the mean identity for an invertible sweeping section without ergodicity remains a separate step. With that mean, comparison with the probabilities $2^{-j}$ gives an entropy bound of $(\ln 2)/a$ for the gap law under $\mu_A$.
- For the invertible system, establish $h_\mu(T,P)=a\,h_{\mu_A}(S,P|_A)$ when $P$ is countable with finite entropy, has $A^c$ as a single atom when nonnull, and distinguishes the preceding-gap classes on $A$. In the full future ambient name, nonblank labels locate visits and the gap at each arrival gives the time since the previous visit. Show that on $A$ the ambient and induced future names determine the same information, and that the future makes the present label deterministic off $A$. The conditional entropy on $A$ then enters with weight $a$. This step uses the future-conditioning formula for countable finite-entropy partitions and does not apply to arbitrary observations along excursions.
- Establish $a\,h_{\mu_A}(S)=h_\mu(T)$ for a Lebesgue probability space when $\bigcup_{n\ge0}T^{-n}A$ is conull, with no finiteness assumption on system entropy. The ergodic sweep page gives this conullness for every positive-measure section in an ergodic system. For the invertible entropy argument, show that the admissible gap-recording partitions can refine any finite partition of $A$ and that their translates generate the ambient sigma-algebra modulo null sets. For a noninvertible map, justify the passage through the natural extension.

## Passing from finite to countable observations

Let $U$ preserve a probability and $Q$ be countable with $H(Q)<\infty$. Keep the first $m$ labels and merge the rest into one atom of $Q_m$. Then $H(Q\mid Q_m)=H(Q)-H(Q_m)\to0$. For a block of length $n$, the chain rule bounds the entropy lost by merging labels by $nH(Q\mid Q_m)$. Hence its per-step rate is the limit of the finite rates. For fixed $n$, finite truncation also gives the chain rule for $Q$-blocks by taking limits in their finite entropies. The successive block increments are therefore $H(Q\mid\bigvee_{j=1}^n U^{-j}Q)$; their Cesàro mean has the same limit as the decreasing increments. To identify it, first use a finite present label $Q_m$: conditional atom probabilities converge as the future windows increase. Returning to $Q$ costs at most $H(Q\mid Q_m)$ under any of these conditioning algebras, including the whole future. This gives the conditional-on-the-future formula for $Q$ itself. Apply it to $P$ under $T$ and to $P|_A$ under $S$; the gap classes must be recoverable from the full partition, not from each finite truncation.

## What a section misses

The following calculation is a deduction from the sweep theorem, not an unrestricted version of it. Work on a standard Borel probability space, up to completion. The sweep $G=\bigcup_{n\ge0}T^{-n}A$ is invariant modulo zero: $T^{-1}G\subseteq G$ and both have the same mass $g\ge a$. On $G$ with its normalised law $\mu_G$, the section has mass $a/g$, and its conditional law and return map are unchanged. Thus $a\,h_{\mu_A}(S)=g\,h_{\mu_G}(T|_G)$ (restrict on a conull invariant representative). No entropy from the complement enters.

For example, disintegrate $\mu=\int\mu_e\,d\eta(e)$ into ergodic laws. Under $\mu_e$, the sweep has mass one if $\mu_e(A)>0$ by ergodicity, and zero otherwise by invariance and countable subadditivity. Consequently the decomposition of $\mu_G$ retains just the components charging $A$, with their weights normalised by $g$. Integrating their entropies gives

$$a\,h_{\mu_A}(S)=\int_{\{e:\mu_e(A)>0\}} h_{\mu_e}(T)\,d\eta(e).$$

This calculation uses the entropy integral for an ergodic decomposition, not continuity under finite mixtures; it never subtracts infinite entropies or conditions on a section of zero component mass. The missing hypothesis in Paulin's E.38 matters even for invertible maps: give equal mass to a fixed point and a bilateral fair-coin shift, and take the fixed point as the section. Its return entropy is zero, whereas the whole system has entropy $(\ln 2)/2$.

## Depends on

- [First positive return map and its normalised section law](../return-maps-and-excursions/return-clock-and-section-law.md)
- [Partition rate and system entropy](../kolmogorov-sinai-entropy/ks-entropy.md)
- [Recurrence on the observation set](../ae-frequently-mem-of-mem.md)

## Proof depends on


- [Information from future observations and exhaustion by partitions](information-in-orbit-names.md)
- [Entropy of a finite label given a σ-algebra](../../../InformationTheory/entropy-and-mutual-information/conditional-entropy-and-mutual-information/quantized-conditional-entropy.md)
- [Convergence of conditional atom probabilities under increasing information](../../../Probability/martingales/levy-s-upward-theorem/levy-upward-theorem.md)
- [Time averages in an ergodic probability space](../ergodic-theorems-and-averages/birkhoff-ergodic-theorem/birkhoff-pointwise-ergodic.md)
- [Conditional Birkhoff limits on the invariant σ-algebra](../ergodic-theorems-and-averages/birkhoff-ergodic-theorem/tendsto-birkhoff-average-cond-exp-ae.md)
- [Conditional laws on standard Borel spaces](../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/exists-regular-conditional-distribution.md)
- [Invariant mixtures](powers-products-and-mixtures.md)
- [Two-sided generator theorem](../kolmogorov-sinai-entropy/ks-entropy-eq-entropy-rel-of-is-generato.md)
- [Positive-measure sets sweep an ergodic system](ergodic-sections-sweep.md)
- [Mean return time in an invertible ergodic system](kac-mean-return-invertible-ergodic.md)

## Sources

- O. Sarig, [*Lecture Notes on Ergodic Theory*](https://www.weizmann.ac.il/math/sarigo/sites/math.sarigo/files/uploads/ergodicnotes.pdf), 3 April 2023, §4.5, Theorem 4.6 and its proof, pp. 116–118. The theorem concerns a spanning section; the partition calculation in the proof assumes invertibility, finite partition entropy, a single outside atom and refinement by the images of the return-time classes.
- F. Paulin, [M2 course in ergodic theory and dynamical systems](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), 2026–27, Theorem 1.2, pp. 33–34 (mean return time); E.17 and solution, pp. 67–68, 74–76 (induced probability and ergodicity); E.38, p. 139 (exercise without the sweep hypothesis).
- B. Forghani, [*Asymptotic entropy of transformed random walks*](https://doi.org/10.1017/etds.2015.90), *Ergodic Theory and Dynamical Systems* 37 (2017), 1480–1491; [2014 preprint](https://arxiv.org/abs/1410.0457), Theorem 2.3, p. 6, for the ergodic transformation-level formula.
- M. Hochman, [*Notes on ergodic theory*](https://math.huji.ac.il/~mhochman/courses/ergodic-theory-2017/notes.pdf), July 2017, §§5.3–5.4, Theorems 5.3.7 and 5.4.1, pp. 39–41, for the disintegration into ergodic laws. J. Buzzi, [*A minicourse on entropy theory on the interval*](https://arxiv.org/abs/math/0611337), 2006, §2, pp. 3–4, for entropy as an integral over those laws. These are the inputs to the calculation on $G$.

# Counting information between successive visits

Let $T$ preserve a probability $\mu$ and let $A$ have measure $a>0$. Write $S(x)=T^{r(x)}x$ on $A$, where $r(x)$ is the first positive return time; set $S(x)=x$ on the null set of nonreturners. A unit of time for $S$ is one visit, not one step of $T$. Abramov's formula converts between the two units when almost every orbit visits $A$. Use the induced probability $\mu_A(B)=\mu(B\cap A)/a$ and natural logarithms throughout.

## Expansion

- Suppose $T$ is an automorphism of a Lebesgue probability space and $A$ sweeps the space. At a visit record the time **since the preceding visit**. The event with recorded value $j$ is $S(\{x\in A:r(x)=j\})$ modulo null sets. These events, together with $A^c$, form a countable partition of finite entropy. Indeed $S$ preserves $\mu_A$, so the recorded gap has the same law as $r$ on $A$; its mean is $1/a$ by Kac's identity. Comparison with the geometric weights $2^{-j}$ bounds its entropy in nats by $(\ln 2)/a$.
- In this invertible setting, let $P$ be a countable measurable partition with finite entropy, constant off $A$ (one atom $A^c$, if nonnull), whose restriction $P|_A$ distinguishes all the recorded gap classes. Then $h_\mu(T,P)=a\,h_{\mu_A}(S,P|_A)$. In the future $P$-name, nonblank labels locate visits; the gap recorded at each arrival tells how many steps elapsed since the preceding visit. On $A$ this identifies the information in future ambient labels with that in future induced labels. The present label costs nothing off $A$ once the future is known, and its conditional entropy on $A$ is integrated with weight $a$. This is a restricted-partition identity, not one for arbitrary observations on an excursion.
- On a Lebesgue probability space, if $\bigcup_{n\ge0}T^{-n}A$ is conull, then $a\,h_{\mu_A}(S)=h_\mu(T)$, also for noninvertible $T$ and infinite entropy. For an ergodic probability system every positive-measure section sweeps. In the invertible proof the admissible observations can refine any finite observation on $A$ while recording the preceding gap; their translates generate the ambient σ-algebra modulo null sets because $A$ sweeps. Sarig passes to the natural extension for the endomorphism case.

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

## Sources

- O. Sarig, [*Lecture Notes on Ergodic Theory*](https://www.weizmann.ac.il/math/sarigo/sites/math.sarigo/files/uploads/ergodicnotes.pdf), 3 April 2023, §4.5, Theorem 4.6 and its proof, pp. 116–118. The theorem concerns a spanning section; the partition calculation in the proof assumes invertibility, finite partition entropy, a single outside atom and refinement by the images of the return-time classes.
- F. Paulin, [M2 course in ergodic theory and dynamical systems](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), 2026–27, Theorem 1.2, pp. 33–34 (mean return time); E.17 and solution, pp. 67–68, 74–76 (induced probability and ergodicity); E.38, p. 139 (exercise without the sweep hypothesis).
- B. Forghani, [*Asymptotic entropy of transformed random walks*](https://doi.org/10.1017/etds.2015.90), *Ergodic Theory and Dynamical Systems* 37 (2017), 1480–1491; [2014 preprint](https://arxiv.org/abs/1410.0457), Theorem 2.3, p. 6, for the ergodic transformation-level formula.
- M. Hochman, [*Notes on ergodic theory*](https://math.huji.ac.il/~mhochman/courses/ergodic-theory-2017/notes.pdf), July 2017, §§5.3–5.4, Theorems 5.3.7 and 5.4.1, pp. 39–41, for the disintegration into ergodic laws. J. Buzzi, [*A minicourse on entropy theory on the interval*](https://arxiv.org/abs/math/0611337), 2006, §2, pp. 3–4, for entropy as an integral over those laws. These are the inputs to the calculation on $G$.

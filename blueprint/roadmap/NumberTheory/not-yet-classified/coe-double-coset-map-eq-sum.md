# The double coset operator on modular forms as a sum over right cosets

Let $\Gamma$ be an
arithmetic subgroup of $\mathrm{GL}_2(\mathbb{R})$, $\alpha \in \mathrm{GL}_2(\mathbb{Q})$, and
$t$ a finite set with $\Gamma \alpha \Gamma = \bigcup_{a \in t} \Gamma a$, the right cosets
$\Gamma a$, $a \in t$, being pairwise disjoint. Then for every modular form $f$ of weight $k$ for
$\Gamma$, the modular form `doubleCosetMap Γ α f` (the trace from $\alpha^{-1} \Gamma \alpha$ to
$\Gamma$ of $f \mid_k \alpha$) is

$$f \mid [\Gamma \alpha \Gamma]_k = \sum_{a \in t} f \mid_k a,$$

with $\mid_k$ Mathlib's weight-$k$ slash action. In particular it does not depend on the
representatives.

## Sources

- J. S. Milne, *Modular Functions and Modular Forms*, course notes, version 1.31 (2017), <https://www.jmilne.org/math/CourseNotes/MF.pdf>, Chapter I, §5, Lemma 5.30 and its proof, p. 80, and p. 83, the action (9) on modular forms; the proof is the one of `CuspForm.coe_doubleCosetMap_eq_sum`, through `ModularForm.sum_quotientFunc_translate_eq_sum`.

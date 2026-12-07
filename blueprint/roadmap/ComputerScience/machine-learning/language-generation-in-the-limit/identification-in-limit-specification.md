# Identification in limit specification

Identification in the limit from positive examples, with Gold's index-valued convention.
The countable type `U` represents the universe of strings; `languages` is a countable family
of nonempty languages, with repetitions in its naming allowed. The supplied membership oracle
answers membership queries exactly. No computability or resource bound is imposed on the
identifier. Language indices and text positions start at zero.

The equality `Set.range w = languages targetIndex` says that a text contains only target
examples and eventually contains every target element; repetitions are allowed. One identifier
is chosen before the target and text, and its output eventually stabilizes to one fixed correct
index. Function-valued convergence is implied by Gold convergence, and is equivalent for the
same identifier when the naming is injective. If two distinct indices name the same target,
outputting them alternately by prefix-length parity converges in language but never in index.
Here languages may be finite and nonempty. Li, Raman and Tewari, Definition 2.7, assume every
support is infinite and require eventual equality of the output hypothesis with the target.
The prefix of length `t` of a text `w` is `Stream'.take t w`.

## Sources

- E. M. Gold, "Language Identification in the Limit", Information and Control 10 (1967); D. Angluin, "Inductive Inference of Formal Languages from Positive Data", Information and Control 45 (1980); J. Li, V. Raman, and A. Tewari, "Generation through the Lens of Learning Theory", COLT (2025), https://arxiv.org/abs/2410.13714.

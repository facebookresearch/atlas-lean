# Conjecture holds

Claimed to hold (unrefereed): Lean target: every finite nonempty oriented digraph (V : Type u) has v with
2*min(|N-(v)|,|N+(v)|) <= |N++(v)|+|N+(v)|. It follows from Seymour's second neighbourhood
conjecture: at a vertex with |N+(v)| <= |N++(v)|, 2*min(in,out) <= 2*out <= second+out.
Seymour's conjecture is claimed to be proved (unrefereed OpenAI manuscript, 2026-09-23;
independent short proof claimed by Bourneuf-Charbit-Coulomb-Thomasse, arXiv:2611.32872, preprint). The implication
Seymour's second-neighbourhood statement -> SullivanMinimumNeighborhood.conjecture.{u} is
kernel-checked in Lean 4.35.0 against the patched modules, including the universe transfer
(Seymour is stated for V : Type, Sullivan for V : Type u; finite V is transported to Fin n). The
entry's own status summary already notes the inequality is claimed to hold at any Seymour vertex. Polarity
is claimed to hold. This records external mathematics; no external Lean proof was replayed or imported by
this migration. Source: OpenAI, "A proof of Seymour's second-neighborhood conjecture",
model-generated manuscript (September 23, 2026), openai/math commit adc7f1241b,
https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/A-proof-of-Seymours-second-neighborhood-conjecture-September-23-2026/paper.pdf;
R. Bourneuf, P. Charbit, S. Coulomb, S. Thomasse, A short proof of Seymour's Second Neighborhood
Conjecture, arXiv:2611.32872, https://arxiv.org/abs/2611.32872. Moved from
`OpenConjectures/Combinatorics/SullivanMinimumNeighborhood`.

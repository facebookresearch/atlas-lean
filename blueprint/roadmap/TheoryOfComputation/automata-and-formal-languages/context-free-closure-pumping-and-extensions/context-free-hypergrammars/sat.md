# Sat

Satisfaction `L ⊢_u (α, Ĝ)`: with the remaining quantifier prefix `qs`
(`true` for `∃`, `false` for `∀`) and the partial assignment `u` (the padded
words chosen so far, one row per quantified variable, in order), the empty
prefix holds when the word assignment of `u` to the `G.k` variables belongs to
the language of the underlying grammar; an existential quantifier holds when
some padded word of a word of `L`, appended to `u`, gives a satisfying
assignment for the rest of the prefix; a universal quantifier holds when every
word of `L` has such a padded word.

# Closure under the six quantitative rules

A relation `R` on quantitative triples
is closed when it contains the skip and assignment cases and is closed under the
sequence, conditional, loop and consequence rules, where `s[a/x]` is `Function.update`.
The added `1` pays for `skip`, for an assignment and for each guard evaluation.

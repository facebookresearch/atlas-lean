# Bin Counter Incr

Increment a binary counter stored as a Boolean list, least
significant bit first. The leading `true`s become `false` and the
first `false` becomes `true`; if there is no `false`, a `true` is
appended. In equations, `binCounterIncr [] = [true]`,
`binCounterIncr (false :: bs) = true :: bs`, and
`binCounterIncr (true :: bs) = false :: binCounterIncr bs`.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Amortized_Examples.thy`; T. Nipkow (ed.), *Functional Data
Structures and Algorithms*, 2025, §19.2.)

# Bin Counter TIncr

The natural-number recursive-equation count of binary-counter
increment: `binCounterTIncr [] = 1`,
`binCounterTIncr (false :: bs) = 1`, and
`binCounterTIncr (true :: bs) = binCounterTIncr bs + 1`.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Amortized_Examples.thy`.)

# Scan

Simultaneous left-to-right scan of occurrence lists. `shared` is a membership oracle for
shared words. The result records the match count and an upper bound on primitive tests,
charging three tests per iteration (two membership tests and one equality test).

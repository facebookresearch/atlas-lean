# Timeout at floor

Given a finite upper bound `B` on expected time and a positive multiplier `c`, stop at
`⌊c B⌋` steps. This respects the real time budget and has error at most `1/c`.

# Exercise 4.9

`bal` runs in linear time in its first argument:
`Tbal n xs ≤ 4 * n + 1`. (The constant 4 counts calls: each call with
parameter `n + 1` spawns at most calls at `(n+1)/2` and
`n - (n+1)/2`, whose parameters sum to `n`; the second is skipped
when the first exhausts the input.)

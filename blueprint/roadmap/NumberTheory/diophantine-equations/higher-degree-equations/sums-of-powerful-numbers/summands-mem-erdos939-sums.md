# Summands mem erdos939 Sums

For `q ≥ 100` coprime to `30`, `summands (q ^ 6) (30 ^ 6)` lies in `Erdos939Sums 6`: it has
`4 = 6 - 2` positive `6`-full elements with gcd `1`, and their sum `(q ^ 6 + 30 ^ 6) ^ 6` is
`6`-full. The bound `q ≥ 100` makes the four elements pairwise distinct (`1000 * 30 ^ 6 ≤ q ^ 6`),
and `Nat.Coprime q 30` makes their gcd `1`: a common prime factor of `q` and `30` would divide all
four.

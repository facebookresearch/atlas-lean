# Ball Next

One Bayes-ball move. A visit to `j` from a child sends the ball to all parents and children
of `j` if `j ∉ K`, and nowhere if `j ∈ K`. A visit from a parent sends it to all parents of `j` if
`j ∈ K`, and to all children of `j` if `j ∉ K` (Shachter 1998, Algorithm 2 with `F = ∅`, steps
3(c), 3(d)).

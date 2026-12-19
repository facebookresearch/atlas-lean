# Boolean games of monotone queries are simple

Let `q` be a monotone Boolean query, read as
a numerical query with values `0` and `1`, and let `D = D_x ∪ D_n` be a database with
exogenous facts `D_x` and endogenous facts `D_n` such that `D_x` does not satisfy `q` and `D`
satisfies `q`. Then the game of `q` on the endogenous facts is a simple game: every coalition is
worth `0` or `1`, the empty coalition is worth `0` and the coalition of all endogenous facts is
worth `1`; and it is monotone. The Shapley value of an endogenous fact is then its Shapley–Shubik
index.

## Sources

- E. Livshits, L. Bertossi, B. Kimelfeld and M. Sebag, *The Shapley value of tuples in query answering*, Logical Methods in Computer Science 17(3) (2021) 22, the remark after Definition 3.1.

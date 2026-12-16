# Query algorithm

A `T`-query algorithm on the finite register `R` applies the unitaries
`U 0, U 1, …, U T` (the values `U t` for `t > T` are not used) with a call to the oracle between
consecutive ones, starting from the basis state `init`, and then measures in the computational
basis; it outputs `out r` when it observes the basis state `r`.

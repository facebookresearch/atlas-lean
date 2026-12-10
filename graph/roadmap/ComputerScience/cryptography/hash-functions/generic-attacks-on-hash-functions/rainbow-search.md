# Rainbow Search

The online phase over a precomputed `table`: for `j = t, …, 1`, rebuild the suffix
chain from column `j` starting with `R j y` and look its endpoint up in the table; on
a match, regenerate that stored chain sequentially and check it for a preimage of `y`,
moving on after a false alarm. The table is passed in so the search never rebuilds
stored endpoints; only suffix steps and regeneration steps count `f`-evaluations.

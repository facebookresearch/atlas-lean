# Moran Generator

The generator of neutral reproduction and successive mutations.
Every ordered replacement-parent pair, including self-parenting, has rate `1 / N`.
For `j : Fin m`, the rate `u j` takes type `j.val` to type `j.val + 1`.
Events that leave the population unchanged cancel against their diagonal contribution.

# The Hoeffding regret bound for Hedge

Starting from unit weights with losses in `[0, 1]` and
learning rate `η > 0`, the algorithm's loss over `T` rounds satisfies
`L ≤ L_i + log n / η + η T / 8` against every expert `i`.

## Sources

- N. Cesa-Bianchi and G. Lugosi, Prediction, Learning, and Games, Cambridge University Press, 2006, Section 2.2, Theorem 2.2.

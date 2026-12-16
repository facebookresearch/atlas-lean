# The Hoeffding regret bound for Hedge

For $n$ experts started from unit weights, with losses
in `[0, 1]` and learning rate `η > 0`, the algorithm's total loss `L` over `T` rounds (the sum over
the rounds of the weighted-average loss) satisfies `L ≤ L_i + log n / η + η T / 8` for every expert
`i`, where `L_i` is the total loss of expert `i`.

## Sources

- N. Cesa-Bianchi and G. Lugosi, Prediction, Learning, and Games, Cambridge University Press, 2006, Section 2.2, Theorem 2.2.

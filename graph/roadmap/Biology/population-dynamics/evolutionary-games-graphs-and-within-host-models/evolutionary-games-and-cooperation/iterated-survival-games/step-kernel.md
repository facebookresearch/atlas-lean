# One step of the iterated survival game

The state is the pair of booleans (individual
alive, partner alive), `true` meaning alive. In a step in which the individual plays `x` and the
partner plays `y`, from the state in which both are alive the next state is the pair of two
independent survival indicators: its law is the product of the Bernoulli law of parameter
`survival a b c d x y`, the probability that the individual survives, and that of parameter
`survival a b c d y x`, the probability that the partner survives, where `survival a b c d`
gives `a` for $C$ against $C$, `b` for $C$ against $D$, `c` for $D$ against $C$ and `d` for $D$
against $D$. A lone survivor, individual or partner, survives with the loner probability `a₀`
whatever it plays, and a dead player stays dead.

## Sources

- O. Salagnac and J. Wakeley, Journal of Mathematical Biology 82 (2021), Article 17, Sect. 1 (Table 1; survival is independent across the two players and across the steps) and Sect. 2 (the transition matrices (2)–(5) are this kernel with the two states in which the individual is dead merged).

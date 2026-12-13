# Law of the steps driving the process

The law `JumpHold.inputMeasure` of the i.i.d.
steps of the jump-chain/holding-time construction with the jump law
`EventJumpHold.jumpPMF (eventRate p N) (eventSucc N)`: each step is a random jump map with
independent coordinates, distributed at each state as the state after the next event, and an
independent exponential clock of rate `1`.

## Sources

- M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Model, Eq. (1) (after an exponential waiting time with parameter `α_n + β_n + ν_n` a type-`n` cell is replaced by one of the three outcomes, with probability proportional to its rate).

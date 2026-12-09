# A stopped output is witnessed by a fixed-budget prefix

Fix a seeded learner with $2^M$ states and horizon $T$. For a signal $s$, seed $\omega$ and pre-generated rows $x_1,\ldots,x_T$, run the same state updates but ignore every stop bit. Write $F_0$ for the state returned at initialization and $F_t$ for the state after the first $t$ labeled rows in this forced run.

On every input, the original terminal tag is $(t,F_t)$ for some $0\le t\le T$. Thus angular success implies membership in the union, over these $T+1$ fixed budgets, of the events that the original time-$t$ output at $(\omega,F_t)$ is within angle $\varepsilon$ of $s$. This is an inclusion, not equality: a later forced prefix might succeed after the actual learner has stopped. Each prefix uses the same $2^M$ states and needs no record of the earlier rows.

## Depends on

- [Seeded finite-state noiseless Gaussian learner](seeded-noiseless-gaussian-learner.md)
- [Terminal](terminal.md)
- [Estimate](estimate.md)

## Proof depends on

- [Run](run-2.md)

## Proof sketch

While the learner is active its state agrees with the forced run. The first stop fixes that time and state permanently, including a stop at initialization. If there is no earlier stop, the horizon supplies the tag.

## Sources

- [Forced execution and the terminal witness, `forcedRun` through `terminal_forced_witness`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianRegression/Execution.lean#L33-L77)
- [Use of the witness to cover success by prefix events](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianRegression/Success.lean#L41-L69)

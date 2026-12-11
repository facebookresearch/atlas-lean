# Joint state law in the iterated survival game

`stateLaw a b c d a₀ f p k` is the law of
the joint state (individual alive, partner alive) after `k` steps of the game when the individual
plays `f t` and the partner plays `p t` in step `t`: the game starts from the point mass at
(alive, alive), and step `t` composes the law with `stepKernel a b c d a₀ (f t) (p t)`.

## Sources

- O. Salagnac and J. Wakeley, Journal of Mathematical Biology 82 (2021), Article 17, Sect. 2 (the Markov chain of individual survival, whose transition matrices change with the actions of the two players).

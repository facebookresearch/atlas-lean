# Gaussian-smoothed cost on the closed unit ball

Take the supremum, over all `x` with
`‖x‖ ≤ 1`, of the extended expected cost at `x + σ • g` for a standard Gaussian vector `g`. The
noise scale is fixed across the ball, and the cost `c` is measurable on the whole input space.

## Sources

- Spielman and Teng, *Smoothed Analysis of Algorithms*, J. ACM 51(3), §1.2, equation (3), p. 389 ([paper](https://courses.cs.duke.edu/cps296.2/spring07/papers/p385-a_spielman.pdf)). Their general definition uses an input-dependent scale.

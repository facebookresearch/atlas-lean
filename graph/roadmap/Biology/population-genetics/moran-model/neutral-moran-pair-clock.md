# The pair clock for neutral Moran replacements

Let $N\ge 1$ be the number of individuals. At each point of a Poisson process
of rate $N^2/2$, draw two labels independently and uniformly from
$\{1,\ldots,N\}$. Use fresh draws independent of the clock at every point.
In this neutral Moran step the first label supplies the type copied to the
second. A draw of the same label twice counts as a step but changes nothing.

The $N^2$ counting processes, one for each ordered pair of labels, are
independent Poisson processes of rate $1/2$. For two distinct labels, the
clock for the unordered pair has rate $1$, with independent fair choices
of direction at its rings. When $N=1$ there is only the self-replacement
clock. The expected number of steps per unit time is $N^2/2$, or $N/2$
generations when a generation means $N$ steps.

## Depends on

- [One-step Moran probabilities at relative fitness one](moran-prob.md)
- [Poisson process](../../../Probability/point-processes/poisson-processes/is-poisson-process.md)
- [Thinning by marks](../../../Probability/point-processes/poisson-processes/thinning.md)

## Proof depends on

- [Poisson thinning](../../../Probability/point-processes/poisson-processes/thinning-2.md)
- [Superposition of independent Poisson processes](../../../Probability/point-processes/poisson-processes/add.md)

## Sources

- R. Gallager, [*Discrete Stochastic Processes*, MIT 6.262, Spring 2011, Chapter 2](https://ocw.mit.edu/courses/6-262-discrete-stochastic-processes-spring-2011/resources/mit6_262s11_chap02/), §2.2, p. 72 (mean count), §§2.3.1–2.3.2 and §2.6 (splitting and combining clocks). Here the routing probabilities are $1/N^2$ for ordered pairs and $1/2$ for the two directions within a pair.
- R. Alkemper and M. Hutzenthaler, [*Graphical Representation of Some Duality Relations in Stochastic Population Models*](https://arxiv.org/abs/0706.3852v1), Electronic Communications in Probability 12 (2007), 206–220, §1, pp. 3–4, (1.8)–(1.9), with $\beta=N/2$ (distinct labels).
- R. Gallager, [*Discrete Stochastic Processes*, MIT 6.262, Spring 2011, Chapter 6](https://ocw.mit.edu/courses/6-262-discrete-stochastic-processes-spring-2011/resources/mit6_262s11_chap06/), §6.4, pp. 279–280 (including steps that leave the state unchanged).

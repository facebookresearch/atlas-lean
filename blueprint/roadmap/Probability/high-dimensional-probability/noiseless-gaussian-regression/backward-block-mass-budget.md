# Backward propagation of local mass through a finite-state stream

Let $\mu$ be a finite measure on $\mathbb R^d$, $d\ge1$, and $J$ a nonempty finite state space with measurable singletons. An update $\delta_{t,j}(x,y)\in J$ is measurable for every time and starting state. At any terminal time $t$ and state $j$, the measurable score $w_{t,j}(s)\in[0,1]$ is a function of the signal. Suppose that, for some $0<C<\infty$ and integers $q\ge2$, $2q\le a\le d$, all these scores satisfy

$$
\int_{B(z,r)} w_{t,j}(s)\,d\mu(s)\le Cr^a
\qquad(z\in\mathbb R^d,\ r>0),
$$

where the balls are closed. From a prescribed state $j$ at time $n$, process $k\ge0$ fresh independent standard Gaussian rows one at a time, with labels $\langle x,s\rangle$, and evaluate the score at time $n+k$ and the resulting state. Let $h_{n,k,j}(s)$ be its expectation over the rows. For every $n,k,j,z,r$ as above,

$$
\int_{B(z,r)} h_{n,k,j}(s)\,d\mu(s)
\le C r^a\left(32768^d |J|^{1/q}\right)^{\lfloor k/q\rfloor+1}.
$$

The state is prescribed, not conditioned on the event that the learner reached it. Consequently the measure on the left is weighted by a continuation score, not normalized to a posterior.

## Depends on

- [Noiseless Gaussian row and label density models](gaussian-projection-density-model.md)

## Proof depends on

## Proof sketch

For a block of $m\le q$ rows the route is a measurable function of the whole block and its labels. The localized projection estimate and finite Hölder inequality multiply the local-mass coefficient by at most $32768^d|J|^{1/q}$: the moment parameter in the one-block estimate is $q-1$, so $q-1+m\le a$. Unroll complete blocks backwards and apply the same bound to the last short block. This gives a floor plus one, including when $q$ divides $k$.

## Sources

- [Polynomial mass on closed balls](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianRegression/Blocks.lean#L25-L27); [the one-block inequality, `blockValue_mass_bound`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianRegression/Blocks.lean#L358-L368).
- [Continuation, block unrolling and the iterated bound `continuation_mass_bound`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianRegression/Stream.lean#L68-L192).

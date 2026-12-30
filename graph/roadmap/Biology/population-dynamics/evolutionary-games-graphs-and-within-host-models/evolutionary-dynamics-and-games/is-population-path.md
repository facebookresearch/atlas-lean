# Is Population Path

A population path in a Markov environment. On finite phenotype and environment sets,
$Q$ and $K$ are respectively the blind switching and environment rate matrices, with
nonnegative off-diagonal entries, zero row sums and positive-rate paths between all pairs
of states. Starting at environment $s_0$, a sequence of jump maps and clocks determines the
path $s(t)$ of $K$ (the random input has law `ctmcInputMeasure`). For nonnegative times the
real sizes $N_x$ are continuous and nonnegative with positive total. Strictly between successive
jump times, starting with time zero, they satisfy

$$
N'_x(t) = k(s(t),x) N_x(t) + \sum_y N_y(t) Q_{yx}.
$$

The real growth rates $k$ can have either sign. The diagonal term is loss to other phenotypes.
This condition is on one input sequence; it asserts no law for that sequence and imposes no
ODE at jumps or after explosion. An empty phenotype set cannot have positive total.

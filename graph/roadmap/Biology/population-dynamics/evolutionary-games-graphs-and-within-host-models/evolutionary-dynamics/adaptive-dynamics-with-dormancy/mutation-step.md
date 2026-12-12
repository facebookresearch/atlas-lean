# Mutation Step

One mutation attempt of the limiting polymorphic evolution sequence, failed invasions included
as self transitions. When the total intensity is positive, resident $i$ is chosen with
probability proportional to its intensity, a step $h$ is drawn from the mutation law at $x_i$,
and the mutant is $y = x_i + \varepsilon h$. With
$f = \lambda_b(y) - \exp(-q y^2/2) \sum_j \alpha_a(y, x_j)\,n_j$ and survival probability
$u = \min(1, \max(0, f/\lambda_b(y)))$, the new state is the settled traits of the residents
plus $y$ with probability $u$, and the state is kept otherwise. When the total intensity is
not positive, the state is kept.

# The log-likelihood is the logarithm of the probability of the observed fates

Let there be
finitely many units, whose equality is decidable. On a probability space, let $A_{i,s}$ be
measurable events, one for each unit $i$ and each day $s \in \mathbb{N}$, where $A_{i,s}$ is the
event that $i$ is infected on day $s$ if it is still susceptible then. Suppose that these events are
jointly independent, across all units and all days, and that $A_{i,s}$ has the probability
$1 - e^{-\lambda_i(s)}$, where $\lambda_i(s)$ is the force of infection of the kernel $h_\theta$ on
$i$ on day $s$. The infectious units of each day, the end of observation and the fate of every unit
are given, not random. Then the log-likelihood of $\theta$ is the logarithm of the probability of
the intersection, over the units, of the events of their given fates, with $\log 0 = -\infty$.

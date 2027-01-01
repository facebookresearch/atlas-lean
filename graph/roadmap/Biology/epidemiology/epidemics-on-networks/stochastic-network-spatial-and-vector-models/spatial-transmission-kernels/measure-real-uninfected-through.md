# Probability of remaining uninfected

Consider units whose equality is decidable, finitely or
infinitely many. On a probability space, let $A_{i,s}$ be measurable events, one for each unit $i$
and each day $s \in \mathbb{N}$, where $A_{i,s}$ is the event that $i$ is infected on day $s$ if it
is still susceptible then. Suppose that these events are jointly independent, across all units and
all days, and that $A_{i,s}$ has the probability $1 - e^{-\lambda_i(s)}$, where $\lambda_i(s)$ is
the force of infection on $i$ on day $s$. Then unit $i$ remains uninfected through day $t$, that is,
no $A_{i,s}$ with $1 \le s \le t$ occurs, with probability $e^{-\Lambda_i(t)}$, where $\Lambda_i(t)$
is the cumulative force through day $t$.

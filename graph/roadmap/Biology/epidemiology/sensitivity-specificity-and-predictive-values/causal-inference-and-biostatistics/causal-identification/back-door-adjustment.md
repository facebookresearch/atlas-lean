# Back-door adjustment formula

One adjustment set can identify the effect of setting several treatments jointly. Its graphical test is pairwise in treatment and outcome nodes; the probability formula uses their **joint** assignments, not a product of separately adjusted outcomes.

Let $G$ be a finite causal DAG. Each node has a finite nonempty state space and a normalized nonnegative conditional probability table given its parents, specified also for parent assignments of zero observational probability. Let $P$ be their product in topological order. An intervention has the [truncated product law](../../../../../ComputerScience/machine-learning/probabilistic-graphical-models/causal-bayesian-networks/joint-mutilate-set.md): replace only the intervened nodes' tables by point masses at the assigned values. Factorization of observations alone does not endow the arrows with this causal meaning.

Let $A,B,Z$ be pairwise disjoint sets of nodes, with $A$ and $B$ nonempty. No member of $Z$ may descend from any member of $A$. For **every** $i\in A$ and $j\in B$, require that $Z$ blocks every simple skeleton path from $i$ to $j$ whose first edge points into $i$. A noncollider on the path blocks it if it is in $Z$; a collider blocks it if neither it nor any descendant is in $Z$. Fix a joint treatment assignment $a$. Assume $P(A=a,Z=z)>0$ for every joint assignment $z$ with $P(Z=z)>0$. Then for every joint outcome assignment $b$,

$$
P^{\operatorname{do}(A=a)}(B=b)
=\sum_{z:\,P(Z=z)>0} P(Z=z)\,\frac{P(A=a,B=b,Z=z)}{P(A=a,Z=z)}.
$$

When $Z$ is empty, the sum has one term (the empty assignment, of mass one). A zero-mass $z$ is omitted, never divided by. The positivity condition is for the **chosen joint** $a$: seeing each coordinate of $a$ separately need not supply the joint cell.

## Sources

- J. Pearl, [“Causal diagrams for empirical research”](https://ics.uci.edu/~dechter/courses/ics-295cr/2021-22_Q2_Winter/reading/biometrika_1995.pdf), *Biometrika* 82 (1995), §3.1, Definition 3 (including its extension to two sets), Theorem 1 and equation (6); §4.3, Theorem 3, Rule 2. The sum above is the finite-state formula restricted to positive-mass strata. For one exposure and one outcome compare the [single-node adjustment formula](../../../../../ComputerScience/machine-learning/probabilistic-graphical-models/causal-bayesian-networks/backdoor-adjustment.md).

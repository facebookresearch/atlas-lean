# Back-door adjustment formula

One adjustment set can identify the effect of setting several treatments jointly. Its graphical test is pairwise in treatment and outcome nodes; the probability formula uses their **joint** assignments, not a product of separately adjusted outcomes.

Let $G$ be a finite causal DAG. Each node has a finite nonempty state space and a normalized nonnegative conditional probability table given its parents, specified also for parent assignments of zero observational probability. Let $P$ be their product in topological order. An intervention has the [truncated product law](../../../../../ComputerScience/machine-learning/probabilistic-graphical-models/causal-bayesian-networks/joint-mutilate-set.md): replace only the intervened nodes' tables by point masses at the assigned values. Factorization of observations alone does not endow the arrows with this causal meaning.

Let $A,B,Z$ be pairwise disjoint sets of nodes, with $A$ and $B$ nonempty. No member of $Z$ may descend from any member of $A$. For **every** $i\in A$ and $j\in B$, require that $Z$ blocks every simple skeleton path from $i$ to $j$ whose first edge points into $i$. A noncollider on the path blocks it if it is in $Z$; a collider blocks it if neither it nor any descendant is in $Z$. Fix a joint treatment assignment $a$. Assume $P(A=a,Z=z)>0$ for every joint assignment $z$ with $P(Z=z)>0$. Then for every joint outcome assignment $b$,

$$
P^{\operatorname{do}(A=a)}(B=b)
=\sum_{z:\,P(Z=z)>0} P(Z=z)\,\frac{P(A=a,B=b,Z=z)}{P(A=a,Z=z)}.
$$

When $Z$ is empty, the sum has one term (the empty assignment, of mass one). A zero-mass $z$ is omitted, never divided by. The positivity condition is for the **chosen joint** $a$: seeing each coordinate of $a$ separately need not supply the joint cell.

## Checking the graphical premise

The criterion is a finite decision procedure on the original graph. Mark the ancestors of $Z$, including $Z$, by following arrows backwards. Reject if any member of $A$ is marked (a forbidden descendant lies in $Z$). For each pair $(i,j)\in A\times B$, enumerate simple skeleton paths from $i$ starting through a **parent** of $i$ and ending at $j$. Reject on the first path for which every interior collider is marked and every interior noncollider is outside $Z$; accept if there is no such path. A direct incoming edge from $j$ has no interior blocker. The enumeration terminates after paths of at most $|V|-1$ edges. It tests this sufficient criterion, not every way to identify an effect; no linear running-time claim is made. Check the observed support separately.

For a two-treatment example use the arrows $Z\to A_1$, $Z\to B$, $A_1\to A_2$ and $A_2\to B$, with a single binary covariate $Z$. The back-door paths $A_1\leftarrow Z\to B$ and $A_2\leftarrow A_1\leftarrow Z\to B$ both meet the conditioned noncollider $Z$. The directed path $A_2\to B$ is not a back-door path. In each stratum give $A_1$ positive probability of both values and let $A_2$ copy $A_1$. Both treatment coordinates then have both values within every positive-mass stratum, but their mixed assignment $(1,0)$ never occurs. Passing the graph test does not fix this.

## Proof

First, $Z$ has the same law after intervention: its ancestral set contains no member of $A$, so none of the conditional tables generating its marginal changes. Next delete the arrows **out of** $A$ for the action/observation test. Every remaining path from $A$ to $B$ starts through an incoming arrow and is blocked by hypothesis; deletion cannot activate a blocked path here. Indeed surviving paths retain their collider orientations, and deletion can only shrink a collider's descendants. Thus $Z$ d-separates $A$ and $B$ in that test graph. Rule 2 exchanges setting $a$ for observing $a$, conditional on each supported $z$. Its two denominators are positive by invariance of the $Z$ marginal and by the stated joint support condition. Sum the resulting conditional probabilities with weights $P(Z=z)$. Deleting outgoing arrows for the test is not the intervention itself, which deletes **incoming** arrows.

For the common-state-space rules, take the disjoint union of all the nodes' finite state spaces and embed each value with its node tag. At well-typed parent tuples extend each table by zero on outputs with the wrong tag; at all other tuples use a point mass on a fixed state of that node. Keep the same parent lists. Each extended table is normalized. Both in the observational law and after an intervention at the original values, configurations with a wrong tag have mass zero; on well-typed configurations the products agree with the originals. Marginalization therefore recovers precisely the same probabilities, with no full-support assumption introduced by the encoding.

## Expansion

Statement prerequisites:

- [The truncated factorization for a set of nodes](../../../../../ComputerScience/machine-learning/probabilistic-graphical-models/causal-bayesian-networks/joint-mutilate-set.md)
- [Back-door criterion for a pair of nodes](../../../../../ComputerScience/machine-learning/causal-inference/identifiability-of-causal-quantities/backdoor-criterion.md)

Proof prerequisites:

- [The truncated factorization for a set of nodes](../../../../../ComputerScience/machine-learning/probabilistic-graphical-models/causal-bayesian-networks/joint-mutilate-set.md)
- [Back-door criterion for a pair of nodes](../../../../../ComputerScience/machine-learning/causal-inference/identifiability-of-causal-quantities/backdoor-criterion.md)
- [Deleting outgoing arrows](../../../../../ComputerScience/machine-learning/probabilistic-graphical-models/causal-bayesian-networks/delete-out.md)
- [d-separation](../../../../../ComputerScience/machine-learning/probabilistic-graphical-models/causal-bayesian-networks/dseparated.md)
- [Rule 2: exchange of action and observation](../../../../../ComputerScience/machine-learning/probabilistic-graphical-models/causal-bayesian-networks/do-calculus-rule2.md)

## Sources

- J. Pearl, [“Causal diagrams for empirical research”](https://ics.uci.edu/~dechter/courses/ics-295cr/2021-22_Q2_Winter/reading/biometrika_1995.pdf), *Biometrika* 82 (1995), §3.1, Definition 3 (including its extension to two sets), Theorem 1 and equation (6); §4.3, Theorem 3, Rule 2. The sum above is the finite-state formula restricted to positive-mass strata. For one exposure and one outcome compare the [single-node adjustment formula](../../../../../ComputerScience/machine-learning/probabilistic-graphical-models/causal-bayesian-networks/backdoor-adjustment.md).

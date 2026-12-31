# Reachability probabilities and logical reduction of Boolean networks

**Random walk on the asynchronous transition graph.** Let $\mathcal A$ be the [asynchronous transition graph](asynchronous-transition-graph-and-stable-states-of-a-boolean-network.md) of a Boolean network $F$ on $\{0,1\}^n$, and give every arc leaving a state $x$ the same probability $1/|\mathrm{succ}(x)|$; at a stable state the walk stays where it is. This defines a Markov chain on $\{0,1\}^n$ whose absorbing states are the stable states. Suppose every terminal strongly connected component of $\mathcal A$ consists of a single stable state. For a set $\Phi$ of stable states forming a phenotype (for example all survival states), the probability that the walk started in a nonempty set $X_0 \subseteq \{0,1\}^n$ of initial conditions (uniformly) is absorbed in $\Phi$ is

$$\pi(\Phi) = \frac{1}{|X_0|}\sum_{x \in X_0} h_\Phi(x), \qquad h_\Phi(x) = \begin{cases} 1 & x \in \Phi,\\ 0 & x \text{ stable},\ x \notin \Phi,\\ \dfrac{1}{|\mathrm{succ}(x)|}\displaystyle\sum_{y \in \mathrm{succ}(x)} h_\Phi(y) & \text{otherwise},\end{cases}$$

and $h_\Phi$ is the unique solution of this linear system. Summed over a partition of the stable states into phenotypes, the $\pi$'s add up to $1$. Mutants (variables fixed to $0$ or $1$) and treatments are modelled by modifying $F$ and recomputing $\pi$, so phenotype probabilities can be compared across model variants even though the uniform arc weights are not calibrated rates.

**Logical reduction.** Let variable $v$ have rule $f_v$ not depending on $x_v$. Hiding $v$ replaces $x_v$ by $f_v(x)$ in the rules of all its targets and removes $v$. Then the stable states of the reduced network are exactly the projections of the stable states of the original network (no stable state is created or lost). Example: with $\mathrm{BCL2} = \mathrm{NF\kappa B}$, $\mathrm{BAX} = \mathrm{C8} \wedge \neg\mathrm{BCL2}$, $\mathrm{MPT} = \mathrm{ROS} \wedge \neg\mathrm{BCL2}$ and $\mathrm{MOMP} = \mathrm{MPT} \vee \mathrm{BAX}$, removing BCL2 and then BAX gives

$$\mathrm{MPT}' = \mathrm{ROS} \wedge \neg\mathrm{NF\kappa B}, \qquad \mathrm{MOMP}' = \mathrm{MPT} \vee (\mathrm{C8} \wedge \neg\mathrm{NF\kappa B}).$$

## Remarks

The source's claims beyond the statement above. In the example above, the roles of BCL2 and BAX as regulators remain encoded in the new rules, so that no activation or inhibition of the article's full model (its master model) is lost (Methods, "Model reduction", p. 13). To see what the reduction does to the probabilities of reaching the attractors, the article also samples trajectories of the master model and of its variants: every variant reaches the same phenotypes as with the reduced model, and the probabilities differ in value for almost all variants (caption of Figure S4).

## Depends on

- [Asynchronous transition graph and stable states of a Boolean network](asynchronous-transition-graph-and-stable-states-of-a-boolean-network.md)

## Proof depends on

- [Asynchronous transition graph and stable states of a Boolean network](asynchronous-transition-graph-and-stable-states-of-a-boolean-network.md)

## Expansion

The absorption probabilities $h_\Phi$ satisfy first-step analysis: from a non-stable state the walk moves to each successor with equal probability. Because every terminal component is a single stable state, from every state some stable state is reachable, so the walk is absorbed with probability one and the system has a unique bounded solution (the transient part of the transition matrix has spectral radius below $1$). Equivalently, $h_\Phi(x)$ is the sum, over the finite walks in $\mathcal A$ from $x$ that end at their first visit to a stable state and end in $\Phi$, of the product of the step probabilities, $1/|\mathrm{succ}(y)|$ for each step out of a state $y$. A walk may repeat states, and for $x \in \Phi$ the only such walk has no step and product $1$. The average of these sums over $x \in X_0$, with the factor $1/|X_0|$, is $\pi(\Phi)$. For the reduction: at a stable state of the original network $x_v = f_v(x)$, so substituting $f_v$ for $x_v$ leaves every target rule's value unchanged, and the projected state is stable in the reduced network; conversely a stable state of the reduced network extends uniquely to the original by setting $x_v = f_v(x)$, which is consistent because $f_v$ does not depend on $x_v$.

## Sources

- L. Calzone, L. Tournier, S. Fourquet, D. Thieffry, B. Zhivotovsky, E. Barillot, A. Zinovyev, "Mathematical modelling of cell-fate decision in response to death receptor engagement", PLoS Computational Biology (2010), Methods ("Boolean formalism, synchronous vs. asynchronous strategy": equal arc probabilities; "Model reduction": BCL2/BAX example) and Results (the subsection on the computation of reachable attractors, with Figure 4 and Figure S4), <https://doi.org/10.1371/journal.pcbi.1000702> (PMC2832675). The article says that the reduction loses no effective regulation for any component removed from its master model; this page reports only what it says of the example. The article computes the probabilities from the physiological initial conditions that it selects (Results, pp. 6 and 7); the condition that $X_0$ is nonempty is this page's.

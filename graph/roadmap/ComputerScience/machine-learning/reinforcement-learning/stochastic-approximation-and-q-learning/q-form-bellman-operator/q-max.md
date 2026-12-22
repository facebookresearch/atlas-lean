# State value of an action-value estimate

Let $S$ be a set of states, not necessarily
finite, $A$ a finite nonempty set of actions and $Q : S \times A \to K$ an action-value estimate
with values in a linearly ordered set $K$. The best action value in state $s$ is
$V(s) = \max_{b \in A} Q(s, b)$.

## Sources

- C. J. C. H. Watkins and P. Dayan, *Technical Note: Q-Learning*, Machine Learning 8 (1992), equation (2).

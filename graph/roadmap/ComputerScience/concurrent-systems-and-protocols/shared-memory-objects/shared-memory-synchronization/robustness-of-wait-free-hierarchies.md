# Robustness of wait-free hierarchies with registers

A hierarchy assigns each object type $T$ a level $h(T)$ in $\{1,2,\ldots\}\cup\{\infty\}$. In the convention of Lo and Hadzilacos, it is *wait-free* if $h(T)$ never exceeds the consensus number of $T$. The *consensus hierarchy*, denoted here by $h_m^r$, takes the consensus number itself as the level. The resources for solving wait-free binary consensus are any number of instances of $T$ and atomic read/write registers, with no other shared objects.

The hierarchy is *robust* if the following holds for every integer $n \ge 1$ attained as a level and every nonempty set $B$ of object types. The source quantifies over every set $B$; the empty set is left out here because, for $n = 1$, it would make every hierarchy fail the condition. If $n$ processes can solve wait-free binary consensus with only instances of types in $B$ and atomic read/write registers, then some $T \in B$ satisfies $h(T) \ge n$.

## Depends on

- [Shared objects with nondeterministic responses](shared-objects-with-nondeterministic-responses.md)
- [Wait-free binary consensus with nondeterministic objects](wait-free-binary-consensus.md)
- [Consensus number](../consensus-number.md)
- [Progress conditions for concurrent implementations](../progress-conditions-for-concurrent.md)

## Sources

- W.-K. Lo and V. Hadzilacos, [“All of Us Are Smarter than Any of Us: Nondeterministic Wait-Free Hierarchies Are Not Robust”](https://www.cs.toronto.edu/~vassos/research/publications/LH01/paper.ps.gz), *SIAM Journal on Computing* 30(3), 689–728 (2000), locators in the authors’ copy linked from [Hadzilacos’s publications list](https://www.cs.toronto.edu/~vassos/research/list-of-publications.html): §1.1, p. 2 (resources), and §2.3, pp. 6–7 (levels and robustness).

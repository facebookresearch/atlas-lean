# Undecidable reachability on automatic infinite linear states

Fix $Ag=\{a,b\}$, the propositions $H,p$, the public action $F_{110}$ and the goal $\Phi_{110}$ for rule 110.

**Theorem.** The input is an automatic presentation of an infinite linear state $S_c$ for some binary configuration $c$ on $\mathbb Z$. The question is whether there exists an integer $m\ge 0$ for which $m$ successive product updates by $F_{110}$ yield a state satisfying $\Phi_{110}$ at its actual world. For $m=0$ the state tested is $S_c$ itself. This problem is undecidable.

Here the input uses the code for pointed S5 presentations. No computable predicate on natural numbers agrees with the answer on every code presenting such a state. The input need not specify periods, a central word or an identification of names with integers.

## Depends on

- [The epistemic planning problem](epistemic-planning-problem.md)
- [Automatic presentations of pointed S5 states](automatic-presentations-of-pointed-s5-states.md)
- [Infinite linear S5 states for binary configurations](infinite-linear-s5-states.md)
- [The public action and search goal for rule 110](rule-110-public-action-and-goal.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Fixed-word reachability for rule 110 is undecidable](rule-110-fixed-word-reachability.md)
- [Effective automatic presentations for periodic backgrounds](automatic-presentation-for-periodic-backgrounds.md)

## Sources

- Sébastien Lê Cong, Sophie Pinchinat and François Schwarzentruber, [Small Undecidable Problems in Epistemic Planning](https://www.ijcai.org/proceedings/2018/0664.pdf), IJCAI 2018, §4.3, Theorem 4 and its proof (p. 4784), which use Theorem 3 and Proposition 1.

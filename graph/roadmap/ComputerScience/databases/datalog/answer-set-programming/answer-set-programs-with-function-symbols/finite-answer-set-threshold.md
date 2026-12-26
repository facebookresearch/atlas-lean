# Recognizing a lower bound on the number of finite answer sets

The following predicate of a pair $(P,n)$ is semi-decidable. Here $P$ is a finite safe normal program allowing function symbols and constraints, and $n$ is a natural number, possibly zero:

$$
P \text{ has at least } n \text{ distinct finite answer sets.}
$$

That is, a single procedure on effective encodings of these pairs halts exactly for the pairs satisfying the bound. Only finite sets of ground atoms that are answer sets of the full Herbrand grounding count. There is no restriction on infinite answer sets.

## Depends on

- [Answer sets of normal programs with function symbols](answer-sets-of-normal-programs.md)
- [Recognizability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Sources

- Lukas Gerlach, David Carral and Markus Hecher, [*Finite Groundings for ASP with Functions: A Journey through Consistency*](https://www.ijcai.org/proceedings/2024/0375.pdf), IJCAI 2024, §2 (p. 3387) and §4.1, proof of Lemma 3, claim $(\dagger)$ (p. 3389).

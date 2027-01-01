# Answer multiplicity counts homomorphisms on databases without repeated facts

Let $Q$ be a conjunctive query without constants or inequalities over a finite relational schema. Its ordered head $\bar h$ has length $k$ and uses only variables occurring in the body. Let $D$ be a bag database of finite support over a set of values $U$ with $D(B)\in\{0,1\}$ for every ground fact $B$.

The canonical database $C_Q$ has the body variables as its elements and the body atoms as its set of facts. The support database $D^+$ has the facts of multiplicity one and the values occurring in them as its elements. A homomorphism $f$ from $C_Q$ to $D^+$ maps elements to elements and carries each fact to a fact of the same relation by applying $f$ in each position. It need not be injective.

Write $\operatorname{Hom}(C_Q,D^+)$ for the set of these maps. For every tuple $t\in U^k$, its multiplicity in the answer to $Q$ on $D$ is

$$
M_Q(D,t)=\left|\{f\in\operatorname{Hom}(C_Q,D^+)\mid f(\bar h)=t\}\right|.
$$

Repeated body atoms impose the same condition on a map. Distinct maps with the same head image each count once. For a Boolean query the multiplicity of $()$ counts all homomorphisms. When there are no variables the empty map counts once if every nullary body fact is present, and zero times otherwise.

## Depends on

- [Answer multiplicity of a conjunctive query on a bag database](output-multiplicity-on-a-bag-database.md)
- [Canonical database](conjunctive-queries-and-the-chandra-merlin-theor/canon-db.md)

## Proof depends on

- [Contribution of a body assignment to the answer bag](contribution-of-a-body-assignment.md)

## Expansion

The equality for each fixed head tuple $t$ remains to be checked. An expansion should establish a bijection between satisfying assignments and homomorphisms that preserves the head image. It should also verify that each such assignment contributes one copy of its head tuple, including for repeated atoms and the empty body.

## Sources

The equality is derived here from the [definition of answer multiplicity](output-multiplicity-on-a-bag-database.md). The [references there](output-multiplicity-on-a-bag-database.md#sources) concern the definition.

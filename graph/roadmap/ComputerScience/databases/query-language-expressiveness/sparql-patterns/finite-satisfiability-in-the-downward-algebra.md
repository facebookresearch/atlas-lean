# Finite satisfiability in the Downward Algebra

An expression of the Downward Algebra is built from one binary relation symbol $R$ by union, difference and composition. On a finite binary relation $J$, the symbol denotes $J$, union and difference are set union and set difference, and composition is given by

$$
(e_1\circ e_2)(J)=\{(x,z):\exists y,\ (x,y)\in e_1(J)\text{ and }(y,z)\in e_2(J)\}.
$$

An expression $e$ is **satisfiable** if $e(J)\ne\varnothing$ for some such $J$.

## Depends on

- [Binary relation as a set of ordered pairs](../../../../SetTheory/sets-functions-relations/binary-relations-as-sets-of-pairs/binary-relation.md)
- [Finite set](../../../../SetTheory/finite-sets/finite-set.md)

## Proof depends on

None.

## Sources

- Xiaowang Zhang, Jan Van den Bussche and François Picalausa, [“On the Satisfiability Problem for SPARQL Patterns”](https://doi.org/10.1613/jair.5028), *Journal of Artificial Intelligence Research* **56** (2016), 403–428, §4, pp. 412–413.

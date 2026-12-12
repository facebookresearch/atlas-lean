# Auxiliary polarities on false-only failure inputs

Let $F$ be a CNF decomposition of a consistency checker with auxiliary variables $Y$ and output $z$. Represent each of two domains by setting its removed inputs false and leaving every other input unset. Suppose unit propagation forces $z$ false on both representations. For every $y\in Y$, if propagation forces $y$ to one truth value on the first representation, it does not force $y$ to the opposite value on the second.

## Depends on

- [CNF decompositions of propagators and consistency checkers](../cnf-decomposition-of-a-propagator.md)

## Proof depends on

None.

## Proof sketch

Set an input false if it is false in either representation and leave the rest unset. This assignment extends both. Opposite deductions about $y$ would give a unit-propagation contradiction on the combined input, whereas a checker decomposition never produces the empty clause.

## Sources

- C. Bessiere, G. Katsirelos, N. Narodytska and T. Walsh, [“Circuit Complexity and Decompositions of Global Constraints”](https://www.ijcai.org/proceedings/2009/0076.pdf), *IJCAI 2009*, pp. 412–418, §4, Lemma 3 and the combined partial assignment in its proof, p. 416.

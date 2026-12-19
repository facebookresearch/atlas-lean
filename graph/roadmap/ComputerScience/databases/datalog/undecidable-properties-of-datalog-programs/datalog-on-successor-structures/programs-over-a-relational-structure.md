# Datalog programs over a relational structure

Let $\mathcal A$ be a [structure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/ModelTheory/Basic.lean#L155 "FirstOrder.Language.Structure") on a finite vocabulary of relation symbols with specified arities. Its universe $A$ may be finite or infinite; each $k$-ary symbol is interpreted as a subset of $A^k$.

A Datalog program $\Pi$ is a finite set of rules of the form

$$
P(\bar x) \leftarrow Q_1(\bar y_1),\ldots,Q_m(\bar y_m).
$$

Each atom applies a relation symbol to a tuple of variables of its arity. Variables may repeat within an atom or be shared between atoms. A variable in the head need not occur in the body. Arity zero is allowed: the only possible tuple of length zero is the empty tuple.

The symbols occurring in rule heads are **intensional**; all other relation symbols occurring in the program are **extensional**. The program is **over** $\mathcal A$ if the vocabulary of $\mathcal A$ contains every extensional symbol of $\Pi$ and none of its intensional symbols.

## Depends on

- [Relational language](../../../../machine-learning/markov-properties-and-structure-learning/statistical-relational-learning-and-lifted-inference/relational-language.md)

## Proof depends on

None (definition).

## Sources

- Martin Grohe and Goetz Schwandtner, [“The Complexity of Datalog on Linear Orders”](https://arxiv.org/pdf/0902.1179v2), *Logical Methods in Computer Science* 5(1:4), 2009, §2.1, pp. 2–4 (atoms and footnote 2, rules, programs over a structure and program length).

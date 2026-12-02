# Erdős Problem 218 (comparisons of consecutive prime gaps)

Let $d_n=p_{n+1}-p_n$, where $p_n$ is the $n$-th prime. Is it true that (i) the set of $n$ with $d_{n+1}\ge d_n$ has natural density $\frac12$, (ii) the set of $n$ with $d_{n+1}\le d_n$ has natural density $\frac12$, and (iii) $d_{n+1}=d_n$ for infinitely many $n$?

## Literature status

**Open (source-reported).** Checked 2026-12-02. The pinned formal-conjectures file categorizes all three statements as open research questions, and the pinned Erdős Problems database lists it as open. This label records those sources' reports; no resolution is asserted.

## Depends on

- [Prime gap](prime-gap.md)
- [Density of a set](../../../additive-number-theory/natural-and-logarithmic-density/has-density.md)

## Proof depends on

No resolution of the question is assumed.

## Expansion

The page states all three parts, each as given by its own formal statement; the formal source has no single main declaration for the record.

An expansion should give the three questions separate statements sharing the same prime-gap and density conventions.

## Sources

- T. F. Bloom, Erdős Problems, Problem #218, https://www.erdosproblems.com/218.
- The Formal Conjectures Authors, formal-conjectures, `FormalConjectures/ErdosProblems/218.lean` at commit `b95b16ced8e2afdb809f0f4ce26f54d78ed680e5`, declarations `Erdos218.erdos_218.variants.le`, `Erdos218.erdos_218.variants.ge`, `Erdos218.erdos_218.variants.infinite_equal_prime_gap`, https://github.com/google-deepmind/formal-conjectures/blob/b95b16ced8e2afdb809f0f4ce26f54d78ed680e5/FormalConjectures/ErdosProblems/218.lean (software statement under Apache License 2.0).
- Erdős Problems database, `data/problems.yaml` at commit `602f474596d89c7b6cf731f7ad9b5e893871d406`, https://github.com/teorth/erdosproblems/blob/602f474596d89c7b6cf731f7ad9b5e893871d406/data/problems.yaml, entry 218 (status record only).

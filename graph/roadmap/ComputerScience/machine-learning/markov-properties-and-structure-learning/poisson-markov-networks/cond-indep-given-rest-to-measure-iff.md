# Cross-ratio criterion for conditional independence given the rest

Let `α` be a
countable type with measurable singletons, `V` a finite type, `P` a probability mass function on
the configurations `V → α`, and `s ≠ t` two nodes. Write `x[s ↦ a, t ↦ b]` for the configuration
`x` with its values at `s` and `t` replaced by `a` and `b`. Then `X_s` and `X_t` are
conditionally independent given all other variables under the law of `P` (`CondIndepGivenRest`,
through `ProbabilityTheory.CondIndepFun`) iff

$$P(x[s \mapsto a, t \mapsto b])\, P(x[s \mapsto a', t \mapsto b'])
  = P(x[s \mapsto a, t \mapsto b'])\, P(x[s \mapsto a', t \mapsto b])$$

for every configuration `x` and all values `a, a', b, b'`.

## Sources

- the conditional form of independence in M. Žitnik and B. Zupan, "Gene network inference by fusing data from diverse distributions", *Bioinformatics* 31(12) (2015), i230–i239, Section 3.1.1; the criterion is the standard factorization of a two-way table.

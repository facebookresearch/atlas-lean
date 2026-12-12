# Abstraction Predicates

For four preorders `L₁`, `L₂`, `L₁'`, and `L₂'`, this record has five predicate fields. `sound`,
`optimal`, and `complete` each take a pair of monotone maps `c : L₁ →o L₁'` and `a : L₂ →o L₂'` and
return a proposition. `programSound` and `programComplete` each take monotone endomorphisms
`c : L₁ →o L₁` and `a : L₂ →o L₂` and return a proposition. The record itself imposes no laws on
these fields.

# Extraction Step

One bounded block of word-RAM instructions: scalar arithmetic, comparisons, random
array reads/writes, one-cell allocation or list cons. Arrays are mutable RAM storage in
this model; this is not a claim about evaluation costs of Lean's persistent values.
Phases allocate cells, propagate colours backwards, propagate mixed ancestors forwards,
scan each string's maximal intervals, then emit each marked node once.

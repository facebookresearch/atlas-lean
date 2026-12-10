# Rank characterization after grounding

An interpretation $I$ is an answer set of a
safe normal program if and only if $I$ models its grounding and there is a single map
$\varphi$ from the ambient ground atom type to $\mathbb{N}$ such that every $a \in I$ has a
ground instance headed by $a$, whose negative premises are all absent from $I$ and whose
positive premises $b$ all belong to $I$ and satisfy $\varphi(b) < \varphi(a)$.

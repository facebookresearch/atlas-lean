# Removing redundant dependencies

Let $A$ be a finite set of attributes with decidable equality. Given two lists of functional
dependencies over $A$, the kept list $k$ and the list $r$ still to examine, removing redundant
dependencies returns $k$ when $r$ is empty. When $r$ is a dependency $g$ followed by a list $r'$, it
continues with the kept list $k$ and $r'$ if $g$ is derivable, with Armstrong's axioms, from the set
of dependencies of $k$ and $r'$ together, and with the kept list $k$ followed by $g$ and $r'$
otherwise.

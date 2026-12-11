# Scale Encoding Definitions

Bundled definitions of measurement scales and graphical expressiveness. A scale on a type
`Object` of objects is a function $\mathrm{Object} \to \mathbb{R}$. For each scale type,
`admissible` is a subgroup of the permutations of $\mathbb{R}$: all of them for nominal, the
strictly increasing ones for ordinal, $x \mapsto ax + b$ with $0 < a$ for interval and
$x \mapsto ax$ with $0 < a$ for ratio, nested from ratio up to nominal. A statement $P$ is
`permissible` when $P(f \circ s) \leftrightarrow P(s)$, a statistic $T$ is `invariant` when
$T(f \circ s) = T(s)$, and a real statistic $T$ is `equivariant` when $T(f \circ s) = f(T(s))$, each
for every scale $s$ and admissible $f$. A set of facts is `expressible` in a language of sentences,
under a semantics that assigns each sentence its set of encoded facts, when some sentence of the
language encodes exactly that set.

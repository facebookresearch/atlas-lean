# Sagiv-Delobel-Parker-Fagin: dependency implication equals propositional implication

Reading attributes as propositional variables turns functional and multivalued dependencies into propositional formulas, and a set of such dependencies implies another exactly when the corresponding formulas do; moreover counterexamples with two tuples always suffice.

**Theorem (Sagiv, Delobel, Parker and Fagin, 1981).** Let $U$ be a finite set of attributes, each ranging over a domain with at least two values, viewed also as propositional variables, and for $X \subseteq U$ write $\bigwedge X$ for the conjunction of its elements ($\top$ if $X = \emptyset$). Translate the functional dependency $X \to Y$ into $\bigwedge X \to \bigwedge Y$, and the multivalued dependency $X \twoheadrightarrow Y$ into $\bigwedge X \to (\bigwedge Y \vee \bigwedge Z)$, where $Z = U \setminus (X \cup Y)$. For every set $\Sigma$ of functional and multivalued dependencies over $U$ and every such dependency $\sigma$, the following are equivalent:

1. every relation over $U$ that satisfies $\Sigma$ satisfies $\sigma$;
2. every relation over $U$ with at most two tuples that satisfies $\Sigma$ satisfies $\sigma$;
3. the translation of $\Sigma$ propositionally implies the translation of $\sigma$.

## Expansion

$1 \Rightarrow 2$ is trivial. For $2 \Leftrightarrow 3$, a two-tuple relation $\{t_1, t_2\}$ corresponds to the truth assignment making an attribute true exactly when $t_1$ and $t_2$ agree on it; since every domain has two values, every assignment arises this way, and a short case check shows that a relation with at most two tuples satisfies a functional or multivalued dependency iff the assignment satisfies its translation (for $X \twoheadrightarrow Y$ the required exchanged tuples are $t_1$ or $t_2$ themselves exactly when the pair agrees on $X \cup Y$ or on $X \cup Z$). For $3 \Rightarrow 1$ one cannot argue from pair agreement alone, because multivalued dependencies are not preserved under taking subrelations. Instead one shows the contrapositive syntactically: if $\sigma$ is not derivable from $\Sigma$ by the sound and complete inference rules for functional and multivalued dependencies, the closure and the dependency basis of the left-hand side of $\sigma$ with respect to $\Sigma$ yield a truth assignment satisfying the translations of $\Sigma$ and falsifying that of $\sigma$; hence propositional implication gives derivability, and soundness of the rules gives 1. The reverse use of the rules, propositional validity of each rule, proves $1 \Rightarrow 3$ through completeness.

Key unstated prerequisites needed before this node is ready for formalization:

- The correspondence between two-tuple relations and truth assignments over the attribute set, assuming two values per attribute.
- Soundness and completeness of the inference rules for functional and multivalued dependencies, and dependency bases.
- Construction of a falsifying assignment from the dependency basis of a non-derivable dependency.

## Depends on

- [Armstrong's theorem](derives-iff-entails.md)

## Proof depends on

- [Armstrong's theorem](derives-iff-entails.md)
- [Inference rules for functional and multivalued dependencies are sound and complete](../dependency-reasoning/fd-and-mvd-inference-rules-are-sound-and-complete.md)

## Sources

- Y. Sagiv, C. Delobel, D. S. Parker and R. Fagin, "An equivalence between relational database dependencies and a fragment of propositional logic", Journal of the ACM 28(3) (1981), pp. 435–453, [doi:10.1145/322261.322263](https://doi.org/10.1145/322261.322263) (main equivalence theorem for functional and multivalued dependencies).

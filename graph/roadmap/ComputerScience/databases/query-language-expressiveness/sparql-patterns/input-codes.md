# Input codes for the Downward Algebra and SPARQL

The source inputs are finite expressions over one binary relation symbol. For
a fixed set $F$ of filter classes, the target inputs are finite patterns in
$\mathrm{SPARQL}(F)$. For machine inputs take three disjoint copies of the
natural numbers. Variable $i$, IRI $i$ and literal $i$ have name codes $3i$,
$3i+1$ and $3i+2$, respectively, starting at $i=0$. Assign fixed, distinct indices
to any two prescribed IRIs $a\ne b$. Names in a pattern are part of the
input. RDF graphs and the abstract sets of terms used in the semantics
are outside the input.

## Coding trees

For natural numbers $a,b$ put

$$
\pi(a,b)=
\begin{cases}
b^2+a & a < b,\\
a^2+a+b & a\ge b,
\end{cases}
\qquad N(a,b)=1+\pi(a,b).
$$

In $N(j,d)$, $j$ is a tag and $d$ is the data for that tag. Read tags within
the indicated grammar. The arguments below are codes in their given order.

- In the Downward Algebra, encode $R$ by $N(0,0)$. Encode union, difference
  and composition of expressions with codes $u,v$ by $N(j,\pi(u,v))$ for
  $j=1,2,3$, respectively.
- Encode a triple by $N(0,\pi(s,\pi(p,o)))$ for subject, predicate and
  object name codes $s,p,o$. Subjects and objects may have any of the three
  name types. Predicates must be variables or IRIs. There is no blank node
  code.
- Encode UNION, AND and OPT of patterns with codes $u,v$ by $N(j,\pi(u,v))$
  for $j=1,2,3$, respectively. Encode FILTER by $N(4,\pi(u,t))$ for pattern
  code $u$ and test code $t$.
- For variable codes $x,y$ and an IRI or literal code $c$, use $N(0,x)$ and
  $N(1,x)$ for bound and negated bound. Variable equality and nonequality
  have codes $N(2,\pi(x,y))$ and $N(3,\pi(x,y))$. Only the latter requires
  $x\ne y$. Constant equality and nonequality have codes $N(4,\pi(x,c))$
  and $N(5,\pi(x,c))$.

A decoder takes a natural number and an expected grammar. It reverses these
rules recursively, failing on zero at a tree node, an unknown tag, nonzero
data for $R$, a failed argument check or a test outside $F$. The choice of
$F$ affects acceptance only. A pattern common to two fragments has the same
code in both.

## Machine inputs

Write $E_{\mathrm{DA}}$ and $E_{\mathrm{SPARQL}}$ for these encoders. For
each encoder $E$ on an input type $X$, the decoder $D$ must satisfy
$D(E(x))=x$ for all $x\in X$. Returning $0$ on failure of $D$ and $1+E(x)$
on success with value $x$ must be primitive recursive. The reductions also
require effective syntax and name operations.

A multi-stack machine for a translation $f$ from expressions to
patterns in the fixed fragment must compute a total function $T$
on natural numbers in binary with
$T(E_{\mathrm{DA}}(e))=E_{\mathrm{SPARQL}}(f(e))$ for every expression $e$.
A decision machine for a predicate on either input type uses the same $E$.
Its total function on binary numbers must return $1$ on $E(x)$ exactly when
the predicate holds at $x$. Both requirements leave the output on invalid
codes unrestricted.

## Depends on

- [The one-symbol Downward Algebra](downward-algebra.md)
- [SPARQL patterns and filter fragments](pattern-syntax.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

Check the [decoding conditions](syntax-operations/decoding.md) for both
grammars. Separately verify [construction and case analysis](syntax-operations/constructors-and-cases.md),
[fresh variable selection](syntax-operations/fresh-variables.md) and
[renaming](syntax-operations/variable-renaming.md). Check that each reduction
and its decision problem use the same numbering, including the prescribed
IRIs. To pass between numbered names and abstract vocabularies, verify that
injectively relabeling the names of a pattern and its finite witnesses
preserves [satisfiability](pattern-satisfiability.md) in both directions.
Keep the kinds of terms and the prescribed IRIs fixed.

## Sources

The choice of codes is derived here.

- Xiaowang Zhang, Jan Van den Bussche and François Picalausa, [*On the Satisfiability Problem for SPARQL Patterns*](https://www.jair.org/index.php/jair/article/download/11013/26174), Journal of Artificial Intelligence Research 56 (2016), 403–428, DOI 10.1613/jair.5028, §§2.1–2.2 and 2.4, pp. 405–407, and §4, pp. 412–417 (input grammars and translations, not a choice of machine codes).
- Mathlib, [encodings, decoders and the round trip](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Encodable/Basic.lean#L50-L56), [coding a decoding result](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Encodable/Basic.lean#L145-L156) and [primitive recursive coding](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/Primrec/Basic.lean#L131-L132).

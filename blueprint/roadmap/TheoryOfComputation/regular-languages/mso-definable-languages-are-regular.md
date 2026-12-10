# MSO-definable languages are regular

Over a finite alphabet $\Sigma$, view a nonempty word $w = a_0 \cdots a_{n-1}$ as the structure with domain $\{0, \dots, n-1\}$, the successor relation, the order $<$ and a unary predicate $P_a$ for each letter $a$. A language of nonempty words is definable by a sentence of monadic second-order logic over these structures if and only if it is regular (the Büchi–Elgot–Trakhtenbrot theorem). From an automaton one writes an existential monadic sentence whose set variables guess the run; from a sentence one builds an automaton by induction, using closure of regular languages under Boolean operations and under projection of an extended alphabet for set quantifiers. The construction from sentences has nonelementary worst-case size.

## Expansion

**Encode assignments in a fixed context.** Choose an ordered context of
individual and set variables containing the free variables of the formula.
Add one bit track per variable to the letters of a nonempty word. In a valid
encoding, each individual track has exactly one $1$, marking its position;
each set track has arbitrary bits, marking membership at each position.
Validity is regular: a finite automaton checks nonemptiness and records, for
each individual track, whether the number of $1$s seen is zero, one, or at
least two. The set tracks need no such check.

**Keep the same context in Boolean steps.** An atomic test can check the
letter or membership bit at a marked position, whether one marked position
precedes another, or whether the marks occur on consecutive positions in
the required order. Intersect the test with validity. To use a common
context for subformulas, ignore any unused tracks in the test, but still
require them to be valid. Conjunction and disjunction then use intersection
and union, and negation takes the complement *within valid encodings*, not
among all words over the extended alphabet.

**Forget one track for an existential quantifier.** Use a fresh bound
variable. Translate its subformula in the enlarged context: for a position
quantifier the additional track must mark exactly one position, while for
a set quantifier it may be any membership track. Relabel each transition by
deleting that track's bit. An accepted enlarged word gives an accepting run
on its projection. Conversely, each transition in an accepting projected
run comes from a transition with an original bit, so the run lifts to an
accepted enlarged word. The lifted word is valid and thus the forgotten
track gives exactly a position or set witness of the required kind. Universal
quantifiers follow by relative negation and existential projection. A sentence
has no free-variable tracks, so the resulting automaton recognizes its
language of nonempty words over $\Sigma$.

This page becomes ready once these prerequisites are stated:

- The syntax and semantics of monadic second-order logic over finite words (statement prerequisite)
- Closure of the regular languages under union, complementation and projection, with the automaton constructions the translation uses (proof prerequisite)

## Sources

- *Logic*, lecture 21 notes, Chennai Mathematical Institute, 3 November 2015, the Büchi–Elgot–Trakhtenbrot theorem with both directions of its proof and the complexity remark, <https://www.cmi.ac.in/~madhavan/courses/logic2015/lectures/lecture21-03nov2015.txt>
- W. Thomas, *Applied Automata Theory*, lecture notes, RWTH Aachen University, Chapters 0 and 1

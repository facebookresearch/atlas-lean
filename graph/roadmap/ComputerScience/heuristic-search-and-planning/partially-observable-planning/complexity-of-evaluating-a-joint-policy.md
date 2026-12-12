# Complexity of evaluating a joint policy in a decentralized POMDP

This node is about the cost of computing the [value of a joint policy](value-of-a-joint-policy.md) of a
[decentralized POMDP](decentralized-pomdps.md) when the model, with rational probabilities and rewards, and the
$n$ local policies, written out as policy trees, are given as input.

## Depends on

- [Decentralized POMDPs](decentralized-pomdps.md)
- [Value of a joint policy in a decentralized POMDP](value-of-a-joint-policy.md)

## Expansion

The statement sought is that, for each fixed number $n$ of agents, the value of an explicitly given joint policy
is computable in time polynomial in the size of the model and of the $n$ policy trees, with the encoding of the
probabilities and rewards stated; without fixing $n$ the statement needs its own source.

The sources read do not state such a bound. Oliehoek and Amato give the cost of evaluating each joint policy by
the backward recursion as $O(|S| \cdot |O_\dagger|^{nh})$, where $|O_\dagger|$ is the size of the largest
individual observation set, and note that evaluating a policy this way takes time exponential in both the
number of agents and the horizon; they state neither a bound in terms of the size of the policy trees nor the
cost of the arithmetic. Bernstein, Givan, Immerman and Zilberstein evaluate a guessed joint policy in time
exponential in the size of the model, through the POMDP over joint observations and its belief-state MDP, in the
proof of their Theorem 1, which places the decision problem in NEXP.

A good expansion finds a source that settles the polynomial bound, or the operation count it rests on, and states
it as a theorem with the input encoding fixed.

## Sources

- F. A. Oliehoek and C. Amato, *A Concise Introduction to Decentralized POMDPs*, SpringerBriefs in Intelligent Systems, Springer, 2016, doi:[10.1007/978-3-319-28929-8](https://doi.org/10.1007/978-3-319-28929-8). Numbering of the version read, the authors' pre-print at <https://www.fransoliehoek.net/docs/OliehoekAmato16book.pdf> (title page "Author version, July 6, 2015"), which lacks the corrections of the copy-editing phase; the copy at <https://www.ccs.neu.edu/home/camato/publications/OliehoekAmato16book.pdf>, dated April 21, 2016 on its title page, has the same text: Section 3.4, the text after equation (3.4.5) (the cost of evaluating each joint policy), and the opening of Section 3.5.
- D. S. Bernstein, R. Givan, N. Immerman and S. Zilberstein, "The complexity of decentralized control of Markov decision processes", *Mathematics of Operations Research* 27(4) (2002) 819–840, doi:[10.1287/moor.27.4.819.297](https://doi.org/10.1287/moor.27.4.819.297). Numbering of the version read, the authors' copy at <http://www.cs.umass.edu/~immerman/pub/bgiz.pdf>: Theorem 1 and its proof in Section 4.

# Reset-net boundedness reduces to depth-boundedness of name nets

Consider reset nets with finite disjoint place and transition sets, unit-weight ordinary arcs, and a specified initial marking of nonnegative token counts. Each reset arc is a pair $(p,t)$ of a place and a transition; for such a pair there is no ordinary arc from $t$ to $p$. A transition requires at least one token at each ordinary input place. It consumes one token per ordinary input arc, adds one per ordinary output arc, and sets every place it resets to zero. In particular, an ordinary input requirement still applies at a reset place.

A $\nu$-Petri net has finite disjoint sets of places and transitions and arc labels that are finite multisets of variables. Creation variables occur only on output arcs, and every non-creation variable on a transition's output arcs also occurs on an input arc of that transition. A marking assigns a finite multiset of names from an infinite set to each place. A firing assigns distinct names to distinct variables of the transition, using names absent from the entire current marking for creation variables. The firing is enabled when the assigned input multisets are present, and it removes them and adds the assigned output multisets. In either model, a reachable marking is one obtained from the specified initial marking by finitely many firings, including zero firings.

There is a polynomial-time transformation from a reset net $N$ of the stated form to an initialized $\nu$-Petri net $N^*$ such that $N$ has finitely many reachable markings if and only if $N^*$ is depth-bounded. Here depth-bounded means that there is a single nonnegative integer $B$ such that $X(q)(a)\le B$ for every reachable marking $X$ of $N^*$, every place $q$ of $N^*$, and every name $a$, where $X(q)(a)$ counts the tokens named $a$ at $q$.

## Depends on

- [Place/transition Petri nets](../../../place-transition-petri-nets.md)
- [Boundedness and safeness of Petri nets](../../../boundedness-and-safeness.md)

## Proof depends on

- [Reachable reset-net markings are projections of reachable name-net markings](reset-net-simulation-by-nu-petri-nets.md)

## Sources

- Fernando Rosa-Velardo and David de Frutos-Escrig, Decidability and complexity of Petri nets with unordered data, Theoretical Computer Science 412 (2011), no. 34, 4439–4451, doi:10.1016/j.tcs.2011.05.007; preprint Decision Problems for Petri Nets with Names, arXiv:1011.3964v1, Section 3, Definitions 1–3, Section 5.5, Proposition 9, and Section 6, Definition 10 and proof of Proposition 12.

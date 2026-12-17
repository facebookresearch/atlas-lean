# Reachable reset-net markings are projections of reachable name-net markings

Let $N$ be a place/transition Petri net with finite disjoint place and transition sets $P$ and $T$, ordinary arc set $F\subseteq(P\times T)\cup(T\times P)$ with unit weights, reset arc set $R\subseteq P\times T$, and initial marking $M_0:P\to\mathbb N$, where $\mathbb N$ includes zero. Assume that $(p,t)\in R$ implies $(t,p)\notin F$; an ordinary input arc and a reset arc may share the same pair $(p,t)$. A transition is enabled when each ordinary input place has at least one token. Firing consumes one token per ordinary input arc, adds one per ordinary output arc, and then sets every reset place of the transition to zero.

A $\nu$-Petri net has finite disjoint sets of places and transitions, with arcs labeled by finite multisets of variables. A creation variable can appear only on output arcs, and every other variable on a transition's output arcs must appear on an input arc of that transition. A marking assigns each place a finite multiset of names from an infinite set. To fire a transition, assign distinct names to distinct variables of that transition, assigning each creation variable a name absent from the entire current marking. The instantiated input multisets must be available at their places; firing subtracts them and adds the instantiated output multisets. In both models, reachability is by a finite sequence of firings, possibly empty.

In polynomial time construct a $\nu$-Petri net $N^*$ with transition set $T$ and places $P\cup\bar P$, where $\bar P$ is a disjoint copy of $P$ and $\bar p$ is the copy of $p$. Choose a distinct ordinary variable $x_p$ and a distinct creation variable $\nu_p$ for each $p\in P$. Use these arc labels, with each listed label having multiplicity one and all unlisted labels empty:

- At $p$, the input arc $p\to t$ is labeled $x_p$ exactly when $(p,t)\in F$, and the output arc $t\to p$ is labeled $x_p$ exactly when $(t,p)\in F$.
- At $\bar p$, put both an input arc $\bar p\to t$ and an output arc $t\to\bar p$ whenever $(p,t)\in F$, $(t,p)\in F$, or $(p,t)\in R$. Label the input arc $x_p$. Label the output arc $\nu_p$ if $(p,t)\in R$ and $x_p$ otherwise.

Initially $\bar p$ holds one token named $a_p$, and $p$ holds $M_0(p)$ copies of $a_p$, with the initial names pairwise distinct. In every reachable marking $X$ of $N^*$, each $\bar p$ has exactly one token; write $a_p(X)$ for its name and $X(p)(a)$ for the multiplicity of name $a$ at $p$. The reachable markings of $N$ are exactly the functions $p\mapsto X(p)(a_p(X))$ obtained from reachable markings $X$ of $N^*$.

If $a\ne a_p(X)$ and $X(p)(a)>0$, then there are a reachable marking $M$ of $N$ and a transition $t$ enabled at $M$ with $(p,t)\in R$ such that $X(p)(a)=M(p)-\mathbf{1}_{(p,t)\in F}$, where the indicator is one if the ordinary input arc exists and zero otherwise. The marking $M$ can be taken to be the projection just before the reset that made these copies inactive: the reset replaces the reference name, and subsequent firings leave those copies untouched. In particular, each positive multiplicity at an original place $p$, whether of the reference name or another name, is at most $M(p)$ for some reachable marking $M$ of $N$.

## Depends on

- [Place/transition Petri nets](../../../place-transition-petri-nets.md)

## Proof depends on

None.

## Sources

- Fernando Rosa-Velardo and David de Frutos-Escrig, Decidability and complexity of Petri nets with unordered data, Theoretical Computer Science 412 (2011), no. 34, 4439–4451, doi:10.1016/j.tcs.2011.05.007; preprint Decision Problems for Petri Nets with Names, arXiv:1011.3964v1, Section 3, Definitions 1–3, and Section 5.5, reset-net definition and Proposition 9 with its proof, pp. 14–15.

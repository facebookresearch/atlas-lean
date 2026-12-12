# Richard theorem: a negative circuit is necessary for sustained oscillations in asynchronous automata networks

In multivalued asynchronous automata networks, sustained oscillations require a negative circuit: if the interaction graph has no negative circuit, every attractor of the asynchronous dynamics is a fixed point.

Let $X=\prod_{i=1}^n\{0,1,\dots,m_i\}$ and $f:X\to X$. The asynchronous state graph has an arc from $x$ to $x+\operatorname{sign}(f_i(x)-x_i)e_i$ for each $i$ with $f_i(x)\ne x_i$. The global interaction graph $G(f)$ has an edge $j\to i$ of sign $s$ if for some $x$ increasing $x_j$ by one changes $f_i$ in direction $s$. An attractor is a terminal strongly connected component of the asynchronous state graph.

**Theorem (Richard, 2010).** Under the hypotheses above, if $G(f)$ has no negative circuit, then every attractor of the asynchronous state graph consists of a single fixed point of $f$; in particular $f$ has a fixed point:

$$
G(f)\ \text{has no negative circuit}\ \implies\ \text{every attractor is}\ \{x\}\ \text{with}\ f(x)=x .
$$

This settles Thomas's second conjecture in the asynchronous discrete setting; the analogous statement with local interaction graphs is false in general, which is why the global graph is used.

## Depends on

- [Asynchronous transition graph and stable states of a Boolean network](../../../../Biology/systems-biology/regulatory-and-signalling-circuits/time-delay-boolean-networks/asynchronous-boolean-network-dynamics/asynchronous-transition-graph-and-stable-states-of-a-boolean-network.md)

## Proof depends on

- [Asynchronous transition graph and stable states of a Boolean network](../../../../Biology/systems-biology/regulatory-and-signalling-circuits/time-delay-boolean-networks/asynchronous-boolean-network-dynamics/asynchronous-transition-graph-and-stable-states-of-a-boolean-network.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Multivalued automata networks and their asynchronous state graphs.
2. Global interaction graph and circuit signs.
3. Proof that without negative circuits the dynamics admits an order in which attractors are trivial.
4. Comparison with the Boolean and continuous analogues.

## Sources

- [A. Richard, *Negative circuits and sustained oscillations in asynchronous automata networks*, Advances in Applied Mathematics 44(4) (2010), 378-392.](https://doi.org/10.1016/j.aam.2009.11.011)

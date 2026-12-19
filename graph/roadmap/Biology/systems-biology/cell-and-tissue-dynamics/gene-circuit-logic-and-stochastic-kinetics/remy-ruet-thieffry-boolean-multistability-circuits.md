# Remy-Ruet-Thieffry theorem: in Boolean regulatory networks multistability requires a positive circuit and attractive cycles require a negative circuit

In Boolean regulatory networks, two or more fixed points of the asynchronous dynamics require a positive circuit in some local interaction graph, and an attractive cycle requires a negative circuit.

Let $f:\{0,1\}^n\to\{0,1\}^n$. For $x\in\{0,1\}^n$ let the discrete Jacobian $J(x)$ have entries $J_{ij}(x)=f_i(\bar x^{j})-f_i(x)$ multiplied by the sign convention of the source, where $\bar x^j$ flips coordinate $j$, and let $G(x)$ be the signed directed graph with an edge $j\to i$ of sign $J_{ij}(x)$ when it is nonzero. The asynchronous dynamics updates one coordinate $i$ with $x_i\ne f_i(x)$ at a time; an attractive cycle is a terminal strongly connected set of the asynchronous state graph that is a cycle.

**Theorem (Remy, Ruet and Thieffry, 2008).** Under the hypotheses above, if no local interaction graph $G(x)$ contains a positive circuit, then $f$ has at most one fixed point; if no $G(x)$ contains a negative circuit, then the asynchronous dynamics has no attractive cycle:

$$
\forall x:\ G(x)\ \text{has no positive circuit}\ \implies\ \#\{x:\ f(x)=x\}\le1 .
$$

These are discrete analogues of Thomas's rules; the positive-circuit statement uses only local graphs, which is stronger than requiring the global interaction graph to lack positive circuits.

## Depends on

- [Interaction graph of a Boolean network](../../../../Biology/systems-biology/stochastic-mass-action-metabolic-control-and-flu/influences.md)
- [Asynchronous transition graph and stable states of a Boolean network](../../../../Biology/systems-biology/regulatory-and-signalling-circuits/time-delay-boolean-networks/asynchronous-boolean-network-dynamics/asynchronous-transition-graph-and-stable-states-of-a-boolean-network.md)

## Proof depends on

- [Interaction graph of a Boolean network](../../../../Biology/systems-biology/stochastic-mass-action-metabolic-control-and-flu/influences.md)
- [Asynchronous transition graph and stable states of a Boolean network](../../../../Biology/systems-biology/regulatory-and-signalling-circuits/time-delay-boolean-networks/asynchronous-boolean-network-dynamics/asynchronous-transition-graph-and-stable-states-of-a-boolean-network.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Boolean networks, discrete Jacobians and local interaction graphs.
2. Asynchronous state transition graph, fixed points and attractive cycles.
3. Positive-circuit theorem by induction on $n$ via restriction to subcubes.
4. Negative-circuit theorem for attractive cycles.

## Sources

- [E. Remy, P. Ruet and D. Thieffry, *Graphic requirements for multistability and attractive cycles in a Boolean dynamical framework*, Advances in Applied Mathematics 41(3) (2008), 335-350.](https://doi.org/10.1016/j.aam.2007.11.003)

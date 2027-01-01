# Successor structures

**Definition.** A *successor structure* is a relational structure $\mathcal B=(B,S^{\mathcal B},N^{\mathcal B})$ with a binary relation $S^{\mathcal B}\subseteq B^2$ and a unary relation $N^{\mathcal B}\subseteq B$, admitting a bijective enumeration $(b_i)_{i\in I}$ of $B$. Here $I=\{0,\ldots,n-1\}$ for some integer $n\geq 1$ in the finite case, and $I=\mathbb N=\{0,1,\ldots\}$ in the infinite case. The relations are exactly

$$
S^{\mathcal B}=\{(b_i,b_{i+1}):i,i+1\in I\},\qquad N^{\mathcal B}=\{b_0\}.
$$

The first element is named by the unary relation $N$, not by a constant symbol. In the one-element case the successor relation is empty. In every finite case the last element has no successor, and in the infinite case every element has one.

## Sources

- Martin Grohe and Goetz Schwandtner, “The Complexity of Datalog on Linear Orders,” *Logical Methods in Computer Science* 5(1), Paper 4 (2009), <https://arxiv.org/pdf/0902.1179v2>, Section 4, p. 6, definition of a successor structure immediately before the Turing machine simulation.

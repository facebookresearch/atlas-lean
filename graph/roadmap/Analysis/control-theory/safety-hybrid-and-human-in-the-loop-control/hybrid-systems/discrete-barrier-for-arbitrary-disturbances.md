# A discrete barrier for arbitrary disturbances

Let $X$ be a set of states, $W$ a set of disturbances and $f:X\times W\to X$ an update map. Let $I,B\subseteq X$ be the initial and unsafe sets. Suppose $V:X\to\mathbb R$ satisfies

$$
V(x)\le 0\quad(x\in I),\qquad V(x)>0\quad(x\in B)
$$

and, for every $x\in X$ and $w\in W$,

$$
V(x)\le 0\quad\Longrightarrow\quad V(f(x,w))\le 0.
$$

For every integer $n\ge 0$, every $x_0\in I$ and every word $(w_0,\ldots,w_{n-1})\in W^n$, let $x_{k+1}=f(x_k,w_k)$ for $0\le k<n$. Then

$$
V(x_k)\le 0\quad\text{and}\quad x_k\notin B\qquad(0\le k\le n).
$$

This includes the empty word, the only word when $W$ is empty. No trajectory from $I$ reaches $B$. The same conclusions hold if the implication above is replaced by $V(f(x,w))\le V(x)$ for every $x\in X$ and $w\in W$.

## Depends on

- [Discrete-time dynamical system (input-driven state-update map)](../discrete-time-systems-and-safety/discrete-time-dynamical-system.md)
- [Reachable sets, forward invariants and safety for discrete dynamics](../discrete-time-systems-and-safety/reachable-sets-forward-invariants-and-safety-for-discrete-dy.md)

## Proof depends on

- [Binary relation as a set of ordered pairs](../../../../SetTheory/sets-functions-relations/binary-relations-as-sets-of-pairs/binary-relation.md)
- [Definition of reflexive transitive closure](../../../../SetTheory/sets-functions-relations/binary-relations-as-sets-of-pairs/reflexive-transitive-closure/definition-of-reflexive-transitive-closure.md)
- [Monotonicity of reflexive transitive closure](../../../../SetTheory/sets-functions-relations/binary-relations-as-sets-of-pairs/reflexive-transitive-closure/monotonicity-of-reflexive-transitive-closure.md)
- [Reflexive transitive closure of a preorder](../../../../SetTheory/sets-functions-relations/binary-relations-as-sets-of-pairs/reflexive-transitive-closure/reflexive-transitive-closure-of-a-preorder.md)

## Sources

- The discrete barrier theorem is derived here.

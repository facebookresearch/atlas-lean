# Poisson equation for the mean absorption time

Let $P$ be a stochastic matrix on a finite nonempty set $S$, and let
$\mathbb E_x$ denote expectation for its Markov chain started at $x$.
Suppose $A\subseteq S$ is closed (no transition leaves $A$) and
$T=\inf\{n\ge 0:X_n\in A\}$ is finite almost surely from every state.
Then $k(x)=\mathbb E_x T$ is finite for every $x$, and $k$ is the
unique real-valued function on $S$ satisfying

$$k(x)=1+\sum_{y\in S}P(x,y)k(y)\quad(x\notin A),\qquad
k(a)=0\quad(a\in A).$$

In particular, if $A=S$, then $k=0$: no step is charged for starting
in $A$.

## Depends on

- [Finite-state Markov chain with a given transition matrix](is-finite-markov-chain.md)
- [Canonical Markov chain measure](../construction-of-markov-chains/markov-chain-measure.md)

## Proof depends on

- [Geometric tail and finite mean of the absorption time](geometric-tail-of-the-absorption-time.md)
- [Markov property of the path law](../markov-and-strong-markov-properties/markov-property-full.md)
- [Dirichlet equation for absorption probabilities](dirichlet-equation-for-absorption-probabilities.md)

## Proof

The geometric tail gives a finite $k(x)$ for every start. From $a\in A$
we have $T=0$. From $x\notin A$, write $T=1+T\circ\theta_1$, where
$\theta_1$ drops the initial state of the path. For an integer $r\ge 1$,
$Y_r=T\wedge r$ is bounded and measurable: it depends only on the
first $r$ steps. Durrett's Theorem 5.2.3 at time one gives

$$\mathbb E_x[Y_r\circ\theta_1]=\sum_{y\in S}P(x,y)\mathbb E_y[Y_r].$$

Let $r\to\infty$. Monotone convergence on both sides gives
$k(x)-1=\sum_yP(x,y)k(y)$, the claimed interior equation.

If $u$ is another real solution, $u-k$ is zero on $A$ and harmonic off
$A$ because the two costs of one step cancel. As in the Dirichlet proof,
replacing the boundary rows by the uniform law makes the matrix
irreducible without changing the interior equation. Proposition 9.1
with zero boundary data gives $u-k=0$ (immediately so when $A=S$).
Equivalently, this step is the [finite-matrix uniqueness principle](https://github.com/facebookresearch/atlas-lean/blob/6c11ada21470838a51782c6c7d38d4fcfdfb6507/MathlibExt/Probability/MarkovChain/AbsorptionProbability.lean#L225-L230)
applied to $u-k$ and $0$: a positive path from $x$ to $a\in A$ in $j$
steps gives $P^j(x,a)>0$, as that principle requires.

Accessibility matters. If $A=\{a\}$ and both $a$ and a second state
$b$ stay put, then $T=\infty$ from $b$. The mean-time equation at $b$
would be $k(b)=1+k(b)$, and the homogeneous equation would leave its
value at $b$ arbitrary.

## Sources

- R. Durrett, *Probability: Theory and Examples*, 5th ed. (2019), [Theorem 5.2.3, pp. 275–276](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=283), proves the Markov property for bounded measurable functions of the future path. The truncations above put the remaining time within that theorem's hypotheses. [Exercise 5.2.11, p. 281](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=289), asks for the mean-time equation and uniqueness; [Exercises 5.2.6–5.2.7, p. 280](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=288), give the corresponding tail and exit-distribution problems.
- D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*, 2nd ed. (2017), [Lemma 1.13, pp. 10–11](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=26) and [Proposition 9.1, p. 117](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=133). The first-entry reduction gives finiteness from the lemma; the proposition gives uniqueness after subtraction, not the inhomogeneous equation itself.

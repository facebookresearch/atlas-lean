# Exponential decay towards the supermarket fixed point

Fix $0<\lambda<1$ and an integer $d\ge2$. Let $q(t)$ be the deterministic
solution of the supermarket equations with initial profile $a\in Y$. Write
$\pi$ for the finite-mean fixed point, with
$\pi_i=\lambda^{(d^i-1)/(d-1)}$ for $i\ge1$.

There are weights $w_i\ge1$ for $i\ge1$ and a rate $\delta>0$, chosen for
these $\lambda,d$, such that the weighted distance

$$
\Phi(t)=\sum_{i\ge1} w_i|q_i(t)-\pi_i|
$$

satisfies $\Phi(t)\le\Phi(0)e^{-\delta t}$ for all $t\ge0$ whenever
$\Phi(0)<\infty$. In particular, the initial distance is finite if $a_j=0$
for some $j\ge1$. Under the same finiteness hypothesis, the ordinary
$\ell^1$ distance $\|q(t)-\pi\|_1$ also tends to zero exponentially.

## Depends on

- [Supermarket queueing model SQ(d) and mean-field tail ODEs](supermarket-queueing-model-sq-d.md)
- [Summable occupancy profiles for the supermarket model](summable-supermarket-occupancy-profiles.md)
- [Well-posedness of the supermarket equations on summable profiles](well-posedness-of-the-supermarket-equations.md)
- [Doubly exponential equilibrium tail of the supermarket mean-field ODE](supermarket-mean-field-ode-and-doubly-exponential-tail.md)

## Proof depends on

- [Doubly exponential equilibrium tail of the supermarket mean-field ODE](supermarket-mean-field-ode-and-doubly-exponential-tail.md): the equilibrium equations used to express the drift in terms of the deviations from $\pi$.

## Expansion

Give the weight construction and the estimate for the upper right derivative
of the weighted sum, including zero deviations and the passage to infinitely
many coordinates. Treat the general power $d$ explicitly: the calculation in
Mitzenmacher's proof is written out for $d=2$.

## Sources

- M. Mitzenmacher, [*The Power of Two Choices in Randomized Load Balancing*](https://www.eecs.harvard.edu/~michaelm/postscripts/tpds2001.pdf), *IEEE Transactions on Parallel and Distributed Systems* 12(10) (2001), §2.2, Lemma 2, p. 1097 (equilibrium), and §2.3, Definition 2, Theorem 3 with its proof and Corollary 1, pp. 1097–1098 (weighted estimate, finite-support case and unweighted conclusion).

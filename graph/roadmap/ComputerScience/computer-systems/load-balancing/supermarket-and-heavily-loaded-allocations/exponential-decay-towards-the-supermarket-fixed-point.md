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

For the stationary limit, Rutten and Mukherjee give a choice of weights with
an additional constraint. Set

$$
i_0=\min\left\{i\ge1:\lambda(2\pi_i+1)<\frac{1+\lambda}{2}\right\}.
$$

There are positive weights $\omega_i$ and a number $1<r<2/(1+\lambda)$,
chosen for these $\lambda,d$, with $\omega_{i_0+k}=\omega_{i_0}r^k$ for
every integer $k\ge1$. For this choice, $\|q(t)-\pi\|_{1,\omega}$ decays
exponentially to zero for every $a\in Y$ with $\|a-\pi\|_{1,\omega}<\infty$.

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
many coordinates. For general $d$, bound the divided difference of
$x\mapsto\lambda x^d$ between $q_i(t)$ and $\pi_i$. Justify the finite
prefix, the transition at $i_0$ and the geometric tail separately, rather
than applying the quadratic estimate at every level.

## Sources

- D. Rutten and D. Mukherjee, [*Load Balancing Under Strict Compatibility Constraints*](https://www.debankur-mukherjee.com/publication/rm20), *Mathematics of Operations Research*, Articles in Advance (2022), §4.3, Theorem 6, (32), p. 14, and Appendix C, (C.1)–(C.6), pp. 22–23 (decay with an eventually geometric weight sequence).
- M. Mitzenmacher, [*The Power of Two Choices in Randomized Load Balancing*](https://www.eecs.harvard.edu/~michaelm/postscripts/tpds2001.pdf), *IEEE Transactions on Parallel and Distributed Systems* 12(10) (2001), §2.2, Lemma 2, p. 1097 (equilibrium), and §2.3, Definition 2, Theorem 3 with its proof and Corollary 1, pp. 1097–1098 (weighted estimate, finite-support case and unweighted conclusion).

# Uniform decay of the scaled ODEs on a time window

Assume (A1) and (A2) of the Borkar-Meyn recursion. Given any $\varepsilon>0$, there are finite $T,R>0$ such that for every $r>R$ and every solution of $\dot x=h_r(x)$ with $\|x(0)\|\le 1$,

$$
\|x(t)\|\le\varepsilon\qquad(T\le t\le T+1).
$$

## Depends on

- [Borkar-Meyn hypotheses for synchronous stochastic approximation](borkar-meyn-hypotheses.md)
- [Forward solution of an autonomous ODE](../../../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-indirect-method/is-forward-solution.md)

## Proof depends on

None.

## Expansion

The proof needs pages for three steps of Borkar and Meyn, §4.1, pp. 460-462:

- under (A1), the fields $h_r$ for $r\ge 1$ and $h_\infty$ are Lipschitz with the Lipschitz constant of $h$, and $h_r\to h_\infty$ uniformly on compact subsets of $\mathbb R^d$ (opening of §4.1, p. 460, by Ascoli's theorem);
- under (A1), the origin is globally exponentially asymptotically stable for $\dot x=h_\infty(x)$, using $h_\infty(cx)=ch_\infty(x)$ for $c>0$ (Lemma 4.1 and its proof, p. 460);
- for each $T>0$ and $\varepsilon>0$ there is $R$ such that, for $r\ge R$, solutions of $\dot x=h_r(x)$ and $\dot x=h_\infty(x)$ with the same initial point in the closed unit ball stay within $\varepsilon$ of each other on $[0,T+1]$ (proof of Lemma 4.4, p. 462).

## Sources

- V. S. Borkar and S. P. Meyn, [*The O.D.E. Method for Convergence of Stochastic Approximation and Reinforcement Learning*](https://faculty.eng.ufl.edu/meyn/wp-content/uploads/sites/671/archive/spm_files/Papers_pdf/ode.pdf), SIAM Journal on Control and Optimization 38(2) (2000), 447-469, Lemma 4.4 and its proof, p. 462; opening of §4.1 and Lemma 4.1, p. 460, for the prerequisites.

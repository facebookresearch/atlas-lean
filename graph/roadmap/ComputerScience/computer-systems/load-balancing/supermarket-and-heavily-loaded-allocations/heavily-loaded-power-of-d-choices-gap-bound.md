# Heavily loaded power-of-d-choices gap bound

When $m$ balls are allocated sequentially into $n$ bins by the greedy $d$-choice algorithm ($d \ge 2$), the gap between the maximum bin load and the average load $m/n$ remains $\frac{\ln \ln n}{\ln d} + O(1)$ with high probability for every $m \ge n$, independent of $m$.

Consider the [$(m, n, d)$ balls-into-bins allocation process](../balls-into-bins-with-d-choices.md) in which $m \ge 1$ balls are placed sequentially into $n \ge 2$ bins using $\mathrm{Greedy}[d]$ with fixed $d \ge 2$: each ball samples $d$ bins independently and uniformly at random and is placed into a least-loaded bin among the $d$ samples. Let $L_{\max}(m, n, d)$ denote the maximum load of any bin after all $m$ balls are placed, and define the *gap* (max height above average) as $L_{\max}(m, n, d) - m/n$.

**Theorem (Berenbrink–Czumaj–Steger–Vöcking, Corollary 1.4).** For every fixed integer $d \ge 2$, every constant $\kappa \ge 1$, and *arbitrary* $m \ge 1$ (including $m \gg n$), there exists a constant $c = c(d, \kappa)$ independent of $m$ and $n$ such that with probability at least $1 - n^{-\kappa}$,

$$
L_{\max}(m, n, d) \le \frac{m}{n} + \frac{\ln \ln n}{\ln d} + c,
$$

and matching lower bounds show that the gap is $\frac{\ln \ln n}{\ln d} \pm \Theta(1)$ with high probability. By contrast, single-choice allocation ($d = 1$) with $m \ge n \ln n$ has gap $\Theta\bigl(\sqrt{(m/n) \ln n}\bigr)$, which grows unboundedly with $m$.

## Proof sketch

The proof combines two regimes. First, for polynomially many balls ($m \le n^\beta$), a refined layered induction tracking the entire load profile (including underloaded bins below $m/n$) bounds the fraction of bins exceeding $m/n + i + \gamma$ by $\exp(-d^i)$ with high probability (Lemma 1.1). Second, to remove the polynomial upper bound on $m$, the authors prove a *short-memory* (rapid mixing in normalized load-difference vectors) coupling theorem for the $\mathrm{Greedy}[d]$ Markov chain: starting from an arbitrary configuration, after $O(\mathrm{poly}(n))$ steps the load-gap distribution couples close in total variation distance to the stationary distribution, which is already controlled by the polynomial-$m$ bound.

## Depends on

- [Balls into bins with d choices](../balls-into-bins-with-d-choices.md)
- [The power of two choices](../the-power-of-two-choices.md)

## Proof depends on

- [Balls into bins with d choices](../balls-into-bins-with-d-choices.md)
- [The power of two choices](../the-power-of-two-choices.md)

## Sources

- P. Berenbrink, A. Czumaj, A. Steger and B. Vöcking, "Balanced Allocations: The Heavily Loaded Case", *SIAM Journal on Computing* 35(6):1350–1385, 2006, [doi:10.1137/S009753970444435X](https://doi.org/10.1137/S009753970444435X), Section 1.2, Lemma 1.1 and Corollary 1.4.

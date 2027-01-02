# Hopenhayn-Prescott stationary distributions of monotone processes

An increasing Markov process on a compact order interval that mixes in the monotone sense, from the top state down and from the bottom state up past a common point, has a unique invariant distribution, and every initial distribution converges weakly to it.

**Setting.** Let $S=[a,b]=\{s\in\mathbb{R}^n:\ a\le s\le b\}$ with the coordinatewise order and $a\le b$, and let $Q$ be a transition function on $S$ with adjoint operator $T^*$. The kernel is increasing if $Tf$ is increasing whenever $f:S\to\mathbb{R}$ is bounded, measurable and increasing. It satisfies the monotone mixing condition if there exist $c\in S$, an integer $m\ge1$ and $\epsilon>0$ such that

$$
Q^m\big(a,\{s\in S:\ s\ge c\}\big)\ge\epsilon\quad\text{and}\quad Q^m\big(b,\{s\in S:\ s\le c\}\big)\ge\epsilon.
$$

**Theorem (Hopenhayn and Prescott 1992).** If $Q$ is increasing and satisfies the monotone mixing condition, then $T^*$ has a unique invariant distribution $\mu^*$, and $(T^*)^k\mu\to\mu^*$ weakly as $k\to\infty$ for every probability measure $\mu$ on $S$.

## Depends on

- [Adjoint Markov operator on distributions](adjoint-markov-operator-on-distributions.md)

## Proof depends on

None.

## Expansion

- Show $T^*$ is increasing in first-order stochastic dominance, so the iterates from the point masses at $a$ and $b$ form increasing and decreasing sequences that bracket every other orbit.
- Use the mixing condition to show that the gap between the two orbits on increasing indicators shrinks geometrically, so both converge on them to the same limit, and so does every orbit.
- Only then assert that the limit is invariant; weak compactness alone does not give this for a kernel that need not be Feller.

## Sources

- [Hopenhayn and Prescott, Stochastic monotonicity and stationary distributions for dynamic economies, Econometrica 60 (1992)](https://doi.org/10.2307/2951526)

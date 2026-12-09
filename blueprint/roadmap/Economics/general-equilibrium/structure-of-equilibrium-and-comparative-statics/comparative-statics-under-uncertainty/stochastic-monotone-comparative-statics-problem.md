# Stochastic monotone comparative statics problem

Let $X$ and $S$ be finite products of subsets of the real line, ordered coordinatewise, and let $\Theta$ be a subset of the real line. Use the induced Borel measurable spaces on the coordinate sets and on $\Theta$, and the product measurable spaces on products. Let $\mu$ be a nonnegative, sigma-finite product measure on $S$.

Let $u:X\times S\to\mathbb{R}$ and $f:S\times\Theta\to\mathbb{R}$ be bounded and measurable, with $f(\cdot,\theta)$ integrable against $\mu$ for each $\theta\in\Theta$. Write

$$U(x,\theta)=\int_S u(x,s)f(s,\theta)\,d\mu(s).$$

For $B\subseteq X$, let $M(\theta,B)$ be the set of all maximizers of $U(\cdot,\theta)$ on $B$.

For sets $A,B\subseteq X$, write $A\succeq B$ when every $a\in A$ and $b\in B$ satisfy $a\vee b\in A$ and $a\wedge b\in B$. A sublattice is a set closed under joins and meets. The proposition (MCS) holds exactly when, for every $\theta_L\leq\theta_H$ in $\Theta$ and every pair of sublattices $B_H\succeq B_L$, one has

$$M(\theta_H,B_H)\succeq M(\theta_L,B_L).$$

Empty feasible sets and empty sets of maximizers are allowed.

## Sources

- S. Athey, “Monotone Comparative Statics Under Uncertainty”, *The Quarterly Journal of Economics* 117(1) (2002), 187–223, Section II.A, <https://doi.org/10.1162/003355302753399481>.

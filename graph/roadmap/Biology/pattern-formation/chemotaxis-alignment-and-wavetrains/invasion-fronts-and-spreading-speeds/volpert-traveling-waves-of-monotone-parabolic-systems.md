# Volpert-Volpert-Volpert theorem on existence, uniqueness and stability of traveling waves for monotone parabolic systems

For monotone (cooperative) reaction–diffusion systems, a bistable connection between two stable equilibria has a unique monotone traveling wave with a unique speed, and the wave is asymptotically stable up to translation.

Let $m \ge 1$, $A = \operatorname{diag}(a_1, \dots, a_m)$ with $a_i > 0$, and $F \in C^2(\mathbb{R}^m; \mathbb{R}^m)$ locally monotone: $\partial F_i/\partial u_j \ge 0$ for $i \ne j$. Consider $u_t = Au_{xx} + F(u)$ on $\mathbb{R}$. Let $w_+ < w_-$ (componentwise) be zeros of $F$ such that all eigenvalues of $F'(w_\pm)$ have negative real parts, and assume every other zero $w$ of $F$ with $w_+ \le w \le w_-$ has $F'(w)$ with an eigenvalue of positive real part (bistable case).

**Theorem (Volpert–Volpert–Volpert 1994).** Under the hypotheses above there is a unique $c \in \mathbb{R}$ and a monotone profile $W \in C^2(\mathbb{R}; \mathbb{R}^m)$, unique up to translation, such that $u(t, x) = W(x - ct)$ solves the system and

$$
W'(\xi) < 0 \ \text{componentwise}, \qquad \lim_{\xi \to -\infty} W(\xi) = w_-, \qquad \lim_{\xi \to +\infty} W(\xi) = w_+ ,
$$

the speed has a minimax representation in terms of $F$ and $A$, and the wave is asymptotically stable with shift in the uniform norm. In the monostable case ($w_+$ unstable) monotone waves exist exactly for $c \ge c^*$, again with a minimax formula for $c^*$.

## Depends on

None.

## Proof depends on

- [Fredholm alternative for second-order linear elliptic boundary-value problems](../../../../Analysis/partial-differential-equations/weak-solutions-of-elliptic-equations/elliptic-fredholm-regularity-and-maximum-principles/fredholm-alternative-for-elliptic-bvp.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Monotone systems, order intervals and the comparison principle
2. Leray–Schauder degree in weighted spaces and the minimax speed formulas
3. Spectral analysis of the linearization at the wave and stability with shift

## Sources

- [A. I. Volpert, *Traveling Wave Solutions of Parabolic Systems*, V. A. Volpert and V. A. Volpert, Traveling Wave Solutions of Parabolic Systems, Translations of Mathematical Monographs 140, American Mathematical Society, 1994](https://doi.org/10.1090/mmono/140)

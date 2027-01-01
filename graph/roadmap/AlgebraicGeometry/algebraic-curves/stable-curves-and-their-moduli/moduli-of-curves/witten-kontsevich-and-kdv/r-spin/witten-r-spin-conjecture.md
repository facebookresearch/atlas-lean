# Faber–Shadrin–Zvonkine theorem on Witten's $r$-spin conjecture

Fix an integer $r\ge 2$. Let $F_g^{(r)}$ be the genus-$g$ potential of the closed $r$-spin descendants, with twists $0\le a\le r-2$ and correlators normalized by $r^{-g}$ against the class $C_{g,\mathbf a}$ of the [descendant series](descendants.md). Write $t_d^a$ for the variable of a marking of twist $a$ and cotangent exponent $d\ge 0$.

**Theorem.** In these descendant variables, with the [Gel'fand–Dikii time convention](tau-functions.md),

$$
Z^{(r)}(t;\hbar)=\exp\!\left(\sum_{g\ge 0}\hbar^{2g-2} F_g^{(r)}(t)\right)
$$

is the unique formal $\tau$-function of the $r$-th Gel'fand–Dikii ($r$-KdV) hierarchy with $Z^{(r)}(0;\hbar)=1$ satisfying the string equation

$$
\frac{\partial Z}{\partial t_0^0} =
\sum_{a=0}^{r-2}\sum_{d\ge 0} t_{d+1}^a\frac{\partial Z}{\partial t_d^a}
+ \frac{1}{2\hbar^2}\sum_{a+b=r-2}t_0^a t_0^b Z,
$$

where the last sum is over ordered pairs of nonnegative twists. It satisfies the [$(r,r+1)$ Airy $W_r$-constraints](airy-constraints.md). For $r=2$ the normalized Witten class is $1$, and $Z^{(2)}$ is the Witten–Kontsevich partition function.

## Depends on

- [Normalized $r$-spin descendants and their partition function](descendants.md)
- [Gel'fand–Dikii $\tau$-functions in descendant variables](tau-functions.md)
- [The $r$-Airy constraints and the string solution](airy-constraints.md)
- [The formal KdV hierarchy for $r=2$](../gelfand-dikii-polynomials-and-kdv-hierarchy.md)
- [Witten's free energy and partition function](../witten-free-energy-and-tau-function.md)

## Proof depends on

- [The Witten–Kontsevich theorem](../witten-kontsevich-theorem.md)
- [Witten's class and the $r$-spin cohomological field theory](witten-class.md)
- [Descendant differentials on the deformed and limiting $r$-Airy curves](airy-correlators.md)
- [The $r$-Airy constraints and the string solution](airy-constraints.md)

## Sources

- [C. Faber, S. Shadrin and D. Zvonkine, *Tautological relations and the $r$-spin Witten conjecture* (arXiv:math/0612510v3, §1.2, Theorem 2; §4.1, pp. 26–27; §4.2, p. 31)][faber2010tautological].
- [S. Charbonnier, N. K. Chidambaram, E. Garcia-Failde and A. Giacchetto, *Shifted Witten classes and topological recursion* (arXiv:2203.16523v2, §1, p. 2; §5.2, (5.13) and Theorem 5.6, pp. 27–28; genus parameter $h=\hbar^2$)][charbonnier2024shifted].
- [T. J. Jarvis, T. Kimura and A. Vaintrob, *Moduli spaces of higher spin curves and integrable hierarchies* (arXiv:math/9905034v4, Theorem 5.4, (55)–(56); Definition 7.2, (66), for the string equation without the genus variable; Theorem 7.5)][jarvis2001higher].

[faber2010tautological]: https://arxiv.org/abs/math/0612510v3
[charbonnier2024shifted]: https://arxiv.org/abs/2203.16523v2
[jarvis2001higher]: https://arxiv.org/abs/math/9905034v4

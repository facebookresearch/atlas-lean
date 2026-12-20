# Markov processes with full support have conditional full support

Let $(S_t)_{t \in [0, T]}$ be a continuous adapted $\mathbb R^d_{++}$-valued process on a filtered probability space satisfying the standing assumptions of the page on [conditional full support](../consistent-price-systems-and-face-lifting/conditional-full-support.md). Suppose there are probability measures $P_x$ on $C^+_x[0, T]$, $x \in \mathbb R^d_{++}$, each with full support $C^+_x[0, T]$, such that $x \mapsto P_x(B)$ is measurable for every Borel set $B$ and, for every $v \in [0, T)$, a [regular conditional distribution](../../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md) of the path $(S_{v + s})_{s \in [0, T - v]}$ given $\mathcal F_v$ is $\omega \mapsto P_{S_v(\omega)} \circ r_v^{-1}$, where $r_v$ restricts a path on $[0, T]$ to $[0, T - v]$. This holds for a time-homogeneous Markov process with continuous paths whose laws $P_x$ started at $x$ have full support. Then $S$ has conditional full support.

## Depends on

- [Conditional full support and consistent price systems](../consistent-price-systems-and-face-lifting/conditional-full-support.md)
- [Regular conditional distribution (kernel form)](../../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md)

## Proof depends on

- [Conditional full support and consistent price systems](../consistent-price-systems-and-face-lifting/conditional-full-support.md)

## Proof

Fix $v \in [0, T)$ and $x$. The restriction map $r_v : C^+_x[0, T] \to C^+_x[0, T - v]$ is continuous for the uniform norms and surjective, since a path on $[0, T - v]$ extends continuously by a constant. If $U \subseteq C^+_x[0, T - v]$ is open and nonempty, then $r_v^{-1}(U)$ is open and nonempty, so $P_x(r_v^{-1}(U)) > 0$ by full support. Hence $P_x \circ r_v^{-1}$ has full support $C^+_x[0, T - v]$. The time shift $s \mapsto v + s$ identifies $C^+_x[0, T - v]$ with $C^+_x[v, T]$ isometrically, so for every $\omega$ the conditional law of $S|_{[v, T]}$ given $\mathcal F_v$ has support $C^+_{S_v(\omega)}[v, T]$, which is conditional full support.

The source cites Stroock and Varadhan (1972) and Revuz and Yor for methods that show that a diffusion has full support; this page does not state such a criterion.

## Sources

- P. Guasoni, M. Rásonyi and W. Schachermayer, "Consistent price systems and face-lifting pricing under transaction costs", *The Annals of Applied Probability* 18(2):491–520, 2008, <https://doi.org/10.1214/07-AAP461>: Section 4.1, Example 4.1.

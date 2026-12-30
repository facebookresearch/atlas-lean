# Lebesgue measure of the tent-map survivor

For a real parameter $a>2$, consider the tent map $T_a(x)=\tfrac{a}{2}(1-|2x-1|)$ on $\mathbb R$. Write $T_a^j$ for its $j$-fold iterate, with $T_a^0(x)=x$.

For each integer $n\ge 0$, let $K_n$ consist of the points $x$ with $T_a^j(x)\in[0,1]$ at every integer time $0\le j\le n$. The points that never leave $[0,1]$ form the set $K=\bigcap_{n\ge 0}K_n$.

For Lebesgue measure $m$ on the real line,

$$
m(K_n)=\left(\frac{2}{a}\right)^n\quad(n\ge 0),\qquad m(K)=0.
$$

## Depends on

- [The real tent map with slope parameter greater than two](real-tent-map-above-slope-two.md)
- [Finite and infinite survival sets of the tent map](survival-sets-of-the-tent-map.md)
- [Lebesgue measure on the real line](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)

## Proof depends on

- [Intervals of finite tent-map itineraries](intervals-of-finite-tent-map-itineraries.md) for the $2^n$ disjoint closed intervals of length $a^{-n}$.
- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md) for measurability of the closed intervals.
- [Lebesgue measure of a closed interval](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/closed-interval.md)
- [Finite additivity of a measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-bi-union-finset.md)
- [Monotonicity of a measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-mono.md) for $K\subseteq K_n$.
- [Powers of a real number of absolute value less than one](../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-sequence-limit.md) with ratio $2/a$.
- [Squeeze theorem for limits in an order topology](../../../Analysis/sequences-and-series/limits-of-real-sequences/squeeze.md) and [uniqueness of a Hausdorff limit](../../../Analysis/sequences-and-series/limits-of-real-sequences/unique-limit.md) for the constant sequence $m(K)$ between $0$ and $(2/a)^n$.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=309), AMS Graduate Studies in Mathematics 140 (2012), author's preliminary version, §11.4, pp. 298–299, (11.15)–(11.18) and the measure calculation between (11.19) and Lemma 11.4.

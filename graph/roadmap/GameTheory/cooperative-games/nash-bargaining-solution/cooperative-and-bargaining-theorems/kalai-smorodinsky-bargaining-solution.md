# Kalai-Smorodinsky bargaining solution

Kalai and Smorodinsky replaced Nash's independence of irrelevant alternatives by individual monotonicity and showed that this singles out a unique two-person bargaining solution: the best feasible point on the segment from disagreement to the ideal point.

**Setting.** A bargaining pair is $(a,S)$ with $a\in\mathbb{R}^2$ and $S\subseteq\mathbb{R}^2$ compact and convex, such that $a\le x$ for all $x\in S$ and some $x\in S$ has $x_1>a_1$, $x_2>a_2$. The ideal point is $b(S)=(b_1(S),b_2(S))$ with $b_i(S)=\max\{x_i:x\in S\}$, and $g_S(t)=\max\{y:(x,y)\in S\text{ for some }x\ge t\}$ for $a_1\le t\le b_1(S)$. A solution $f$ assigns $f(a,S)\in S$ and satisfies Pareto optimality (no $y\in S$ with $y\ge f(a,S)$, $y\ne f(a,S)$), symmetry (swapping coordinates of $a$ and $S$ swaps $f$), and invariance under positive affine transformations of each utility. It is monotone if, whenever $b_1(S_1)=b_1(S_2)$ and $g_{S_1}\le g_{S_2}$, one has $f_2(a,S_1)\le f_2(a,S_2)$.

**Theorem (Kalai and Smorodinsky 1975).** There is exactly one monotone solution. It assigns to $(a,S)$ the maximal point of $S$ on the segment from $a$ to $b(S)$:

$$
f(a,S)=a+t^*\bigl(b(S)-a\bigr),\qquad t^*=\max\{t\in[0,1]:a+t(b(S)-a)\in S\}.
$$

**Conventions.** Assumptions give $b(S)>a$ coordinatewise, so the segment has positive slope and $t^*>0$; the selected point is strongly Pareto optimal because weakly efficient boundary pieces of a convex $S$ can meet that segment only at $b(S)$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Kalai, E., and Smorodinsky, M. (1975). Other solutions to Nash's bargaining problem. Econometrica 43, 513-518. [doi:10.2307/1914280](https://doi.org/10.2307/1914280)

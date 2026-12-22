# Picard–Lindelöf existence on a closed time interval

Let $E$ be a real Banach space, $I=[t_-,t_+]$, $t_0∈I$, and $x_0∈E$. Let $a,r,L,K≥0$. Assume a field $v:ℝ×E→E$ is $K$-Lipschitz in its space variable on the closed ball $B$ of radius $a$ about $x_0$ for each time in $I$, continuous on $I$ for each fixed point of $B$, and bounded in norm by $L$ on $I×B$. If $L\max(t_+-t_0,t_0-t_-)≤a-r$, then for each $x$ in the closed ball of radius $r$ about $x_0$ there is a curve $γ:ℝ→E$ with $γ(t_0)=x$ and derivative $v(t,γ(t))$ within $I$ at each $t∈I$.

## Idea

The margin between the two radii controls how far the field can carry the curve before it reaches either end of the interval. The statement supplies a solution; it does not itself assert uniqueness.

## Statements

- [Solving from any point of an inner ball](solving-from-any-point-of-an-inner-ball.md) (`IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt`)

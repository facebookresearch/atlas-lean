# Reading an edge

Let $u$ and $w$ be natural numbers, $r$ a list of bits, $v$ a Boolean
state and $S$ stack contents in which the stacks $U$ and $V$ are empty and stack $X$ holds, top
first, the bit symbols of $u$ copies of $\mathrm{true}$, then $\mathrm{false}$, then $w$ copies of
$\mathrm{true}$, then $\mathrm{false}$, then $r$. Then $u + w + 2$ steps of the BINARY CSP
emitter lead from label $\mathrm{rdU}$ with state $v$ and stacks $S$ to label $\mathrm{cmp}$ with
some state and some stacks $S'$ such that $S'(X)$ holds the bit symbols of $r$, $S'(U)$ and
$S'(V)$ hold exactly $u$ and $w$ copies of the counter unit, and every stack other than $X$, $U$
and $V$ is unchanged.

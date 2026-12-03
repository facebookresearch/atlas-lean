# An edge cut off by the end of the input

Let $r$ be a list of bits on which reading a
unary length prefix fails, or returns some number and a rest on which reading a unary length
prefix fails. Then for every Boolean state $v$ and all stack contents $S$ whose stack $X$ holds
the bit symbols of $r$, top first, $|r| + 1$ steps of the BINARY CSP emitter lead from label
$\mathrm{rdU}$ with state $v$ and stacks $S$ to label $\mathrm{bad}$ with some state and some
stacks that agree with $S$ on every stack other than $X$, $U$ and $V$.

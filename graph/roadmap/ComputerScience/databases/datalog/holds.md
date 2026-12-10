# Holds

Satisfaction at a time $t$ in an interpretation $I$, where $w$ is the operator's window read as
an interval. `top` always holds and `bot` never holds; the atom of a proposition $p$ holds when
$p \in I(t)$. `pastSome` holds when its operand $a$ holds at some $s$ with $t - s \in w$, and
`futureSome` when $a$ holds at some $s$ with $s - t \in w$; `pastAll` holds when $a$ holds at every
$s$ with $t - s \in w$, and `futureAll` when $a$ holds at every $s$ with $s - t \in w$. `since`
holds when its right operand $b$ holds at some $s$ with $t - s \in w$ and its left operand $a$ holds
at every $u$ with $s < u < t$; `until` holds when $b$ holds at some $s$ with $s - t \in w$ and $a$
holds at every $u$ with $t < u < s$.

So since and until test the left operand only at strictly intermediate points; the witness for the
right operand may be the current time if the window contains zero.

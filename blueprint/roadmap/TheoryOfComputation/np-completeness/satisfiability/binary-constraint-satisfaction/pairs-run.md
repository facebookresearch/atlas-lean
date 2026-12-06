# The pair loop

From `pr f` with $C$ holding a raw relation $r$, $U$ and $V$ the register
contents of $u$ and $w$, and the work stacks of the loop empty, the machine reaches, within
$16(|r| + 1) + |rc(u)| + |rc(w)|$ steps, `con` if $r$ decodes to a relation $P$ and $f$ holds or
$(u, w) \in P$, and `no` otherwise; on success $C$, $U$ and $V$ are empty and every other stack
except the sink is kept.

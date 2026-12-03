# One edge

Let $u$ and $w$ be natural numbers, $r$ a list of bits, $v$ a Boolean state and
$S$ clean stack contents in which stack $X$ holds, top first, the bit symbols of $u$ copies of
$\mathrm{true}$, then $\mathrm{false}$, then $w$ copies of $\mathrm{true}$, then
$\mathrm{false}$, then $r$. Then within at most $720 (u + w + 2)$ steps the BINARY CSP emitter
goes from label $\mathrm{ed}$ with state $v$ and stacks $S$ back to label $\mathrm{ed}$ with some
state and some clean stacks $S'$ in which $X$ holds the bit symbols of $r$; $Z$ holds the reverse
of the self-delimiting frame of the canonical encoding of the constraint $(u, w, R)$, where $R$
is the relation of the edge constraint of $u$ and $w$, followed by the old contents of $Z$; and
$O$ and $N$ are unchanged.

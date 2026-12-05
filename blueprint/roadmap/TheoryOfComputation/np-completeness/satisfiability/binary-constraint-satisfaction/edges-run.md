# All edges

Let $es$ be a list of pairs of natural numbers, $v$ a Boolean state and $S$
clean stack contents in which stack $X$ holds the bit symbols of the edge bits of $es$. Then
within at most $720 m + 1$ steps, where $m$ is the number of edge bits of $es$, the BINARY CSP
emitter goes from label $\mathrm{ed}$ with state $v$ and stacks $S$ to label $\mathrm{fin}$ with
some state and some stacks $S'$ in which $Z$ holds the reverse of the concatenation, over the
pairs $(u, w)$ of $es$ in order, of the self-delimiting frames of the canonical encodings of the
constraints $(u, w, R)$, with $R$ the relation of the edge constraint of $u$ and $w$, followed by
the old contents of $Z$; and $O$ and $N$ are unchanged.

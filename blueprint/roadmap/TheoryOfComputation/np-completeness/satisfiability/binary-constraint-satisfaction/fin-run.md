# Writing the output

Let $n$ be a natural number, $F$ a list of bits, $v$ a Boolean state
and $S$ stack contents in which $Z$ holds the reverse of $F$, $O$ is empty and $N$ holds exactly
$n$ copies of the counter unit. Then exactly $|F| + n + 3$ steps of the BINARY CSP emitter lead
from label $\mathrm{fin}$ with state $v$ and stacks $S$ to label $\mathrm{done}$ with some state
and some stacks $S'$ in which $O$ holds $n$ copies of the domain block, then $\mathrm{false}$,
then $F$.

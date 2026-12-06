# Writing the first endpoint in binary

Let $u$ be a natural number, $\mathit{out}$ a list
of bits, $v$ a Boolean state and $S$ stack contents in which $U$ holds exactly $u$ copies of the
counter unit, the copies $\mathrm{un}(A)$, $\mathrm{un}(H)$ and $\mathrm{un}(T)$ are empty and
$\mathrm{un}(O)$ holds $\mathit{out}$. Then within at most $709 u + 306$ steps the BINARY CSP
emitter goes from label $\mathrm{mvU}$ with state $v$ and stacks $S$ to label $\mathrm{frm}$ with
some state and some stacks $S'$ in which $\mathrm{un}(O)$ holds the self-delimiting frame of the
binary representation of $u$ followed by $\mathit{out}$, the stacks $U$, $\mathrm{un}(A)$,
$\mathrm{un}(H)$ and $\mathrm{un}(T)$ are empty, and every stack other than these four and
$\mathrm{un}(O)$ is unchanged.

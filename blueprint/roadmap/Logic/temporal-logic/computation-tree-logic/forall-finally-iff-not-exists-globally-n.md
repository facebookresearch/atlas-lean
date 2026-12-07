# On serial systems $\mathrm{AF}$ is $\neg\mathrm{EG}\,\neg$

Let $\varphi$ be a CTL
formula and $s$ a state of a serial labelled transition system with a valuation of the atoms.
Then $s$ satisfies $\mathrm{AF}\,\varphi$ if and only if $s$ does not satisfy
$\mathrm{EG}\,\neg\varphi$.

A serial system has no deadlocked states, so every maximal path is infinite and $\mathrm{AF}$
recovers its classical form.

## Worked example: the print job

Call the three states $i$ (idle), $q$ (queued) and $d$ (done). The initial state is $i$; only $d$ has the completion label. The successor sets are $\{q\}$ at $i$, $\{q,d\}$ at $q$ and $\{d\}$ at $d$. In particular the graph is serial, as the duality requires. Eventuality includes the present position.

Write $S=\{i,q,d\}$ and $D=\{d\}$. For a set $X$, let $E(X)$ consist of the states with at least one successor in $X$, and $A(X)$ of those with every successor in $X$. Labeling states from the inside out gives the following iterations. Each entry is the whole set, not just the states newly added or removed. Stop when an update returns the previous set; the repeated entry is marked “fixed.”

| Formula | Update | Start | First | Second | Third | Fourth |
|---|---|---|---|---|---|---|
| $\mathrm{EF}\,\mathit{done}$ | $D\cup E(X)$ | $\varnothing$ | $\{d\}$ | $\{q,d\}$ | $S$ | $S$ (fixed) |
| $\mathrm{AF}\,\mathit{done}$ | $D\cup A(X)$ | $\varnothing$ | $\{d\}$ | $\{d\}$ (fixed) | | |
| $\mathrm{EG}\,\neg\mathit{done}$ | $(S\setminus D)\cap E(X)$ | $S$ | $\{i,q\}$ | $\{i,q\}$ (fixed) | | |

The first two operators are monotone. Starting at the empty set gives their **least** fixed points: $q$ enters the first when its finish successor $d$ appears; it never enters the second because its wait successor is $q$ itself. Merely solving the fixed-point equation is not enough: $S$ is also fixed by the second update, but would incorrectly count indefinite waiting as eventual completion.

The last row starts at the opposite end. Its **greatest** fixed point retains states from which one can keep choosing a non-done successor forever. The self-loop witnesses this at $q$; $i$ reaches that loop in one step. Taking the complement gives $\{d\}$, exactly the universal row. Thus a successful run out of $q$ witnesses $\mathrm{EF}\,\mathit{done}$, while $q,q,q,\ldots$ refutes $\mathrm{AF}\,\mathit{done}$ there.

## Sources

- M. Fredrikson, [*CTL model checking*, CMU 15-414, Lecture 22](https://www.cs.cmu.edu/~15414/s23/s22/s21/s20/lectures/22-ctl-checking.pdf#page=2), §2 on monotone fixed points and §2.1, Theorem 3, on the existential and universal predecessor equations. The table applies those equations to the graph above.

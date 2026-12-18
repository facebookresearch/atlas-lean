# Termination-insensitive noninterference for programs with output

Let a labelled transition system on configurations $\langle C, (L, H)\rangle$, a command $C$ with a low (public) memory $L$ and a high (secret) memory $H$, be deterministic: each configuration has at most one outgoing transition, with its label and its successor. Every label $\ell$ is a low observable output. For a command $C$, a low memory $L$ and a finite sequence $\vec\ell$ of outputs, the *knowledge* $k(C, L, \vec\ell)$ is the set of high memories $H$ from which a finite run of $\langle C, (L, H)\rangle$ emits $\vec\ell$; the sequence is possible when its knowledge is nonempty. $C$ satisfies *termination-insensitive noninterference* if for every low memory $L$, every finite output sequence $\vec\ell$ (possibly empty) and every output $\ell$ such that $\vec\ell\ell$ is possible,

$$k(C, L, \vec\ell\ell) = \bigcup_{\ell'} k(C, L, \vec\ell\ell'),$$

the union over all outputs $\ell'$: the value of each output teaches nothing beyond the fact that some output occurs.

## Remarks

Askarov, Hunt, Sabelfeld and Sands (Section 2, Definitions 2–5) model a deterministic program $C$ by a labelled transition system on configurations $\langle C, M\rangle$, where a memory $M = LH$ is a pair of a low part $L$ and a high part $H$, and a step $\langle C, M\rangle \xrightarrow{\ell} \langle C', M'\rangle$ produces a low observable output $\ell$; $\langle C, M\rangle\Uparrow$ means that no further output follows. Their observations $\vec\alpha$ range over output sequences $\vec\ell$ and $\vec\ell\Uparrow$, with $\mathrm{Obs}(C, L) = \{\vec\alpha \mid \langle C, LH\rangle \xrightarrow{\vec\alpha} \text{ for some } H\}$ and the attacker's [knowledge](../output-observations/output-knowledge.md) $k(C, L, \vec\alpha) = \{H \mid \langle C, LH\rangle \xrightarrow{\vec\alpha}\}$. The condition above is on unmarked observations: $\vec\ell$ need not be maximal, and nothing is required of the knowledge gained by observing divergence, $\vec\ell\Uparrow$.

It generalizes the batch-job condition of [Volpano–Smith–Irvine noninterference](noninterference-for-the-volpanosmithirvine-type.md), which ignores nonterminating runs and intermediate outputs, and is weaker than requiring $k(C, L, \vec\ell\alpha) = k(C, L, \vec\ell)$ for every observation, the termination-sensitive condition.

## Sources

- A. Askarov, S. Hunt, A. Sabelfeld and D. Sands, "Termination-insensitive noninterference leaks more than just a bit", *Computer Security – ESORICS 2008*, Springer, 2008, copy at <https://www.cse.chalmers.se/~andrei/esorics08.pdf>: Section 2, Definitions 2–5.

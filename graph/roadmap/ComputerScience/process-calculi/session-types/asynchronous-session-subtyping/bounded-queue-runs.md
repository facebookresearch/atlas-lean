# Bounded non-termination of a queue machine

Let $M=(Q,\Sigma,\Gamma,\#,s,\delta)$ have finite state set $Q$, start state $s\in Q$, finite queue alphabet $\Gamma$, input alphabet $\Sigma\subseteq\Gamma$, marker $\#\in\Gamma\setminus\Sigma$ and total transition function

$$
\delta:Q\times\Gamma\longrightarrow Q\times\Gamma^*.
$$

On input $x\in\Sigma^*$, including the empty word, start in $(s,x\#)$. For $a\in\Gamma$ and $u\in\Gamma^*$, the step from $(q,au)$ goes to $(r,uv)$ where $\delta(q,a)=(r,v)$. The appended word $v$ may be empty. A configuration with empty queue has no successor.

**Bounded non-termination** holds for $(M,x)$ if there is a natural number $b$ such that every configuration $(q,w)$ reached in zero or more steps satisfies

$$
1 \le |w| \le b.
$$

The lower bound excludes termination. The upper bound concerns all queue contents on this input, not just the words appended by individual steps.

**Input convention.** Number states and queue symbols separately from zero, using consecutive integers. Take the binary expansion of a positive natural number, remove the leading $1$, and read each field $n$ as $n$ ones followed by a zero. Read, in order:

1. $|Q|,|\Gamma|$, the increasing list of symbols of $\Sigma$, the marker and the start state;
2. for each $(q,a)$ in lexicographic order, the next state and the list of symbols appended;
3. the list of input symbols of $x$.

Prefix each list by its length. Reject zero, malformed data, out-of-range entries, violations of the stated conditions and leftover bits.

## Depends on

None.

## Proof depends on

None.

## Sources

- Mario Bravetti, Marco Carbone and Gianluigi Zavattaro, *On the Boundary between Decidability and Undecidability of Asynchronous Session Subtyping*, [author's accepted manuscript](https://cris.unibo.it/handle/11585/620965) and [arXiv:1703.00659v3](https://arxiv.org/pdf/1703.00659v3), Definition 4.1 and the following transition and acceptance conventions (p. 31), Definition 4.3 and the predicate in Lemma 4.4 (pp. 33–34). The binary format is an input convention here. Publisher edition: [*Theoretical Computer Science* 722 (2018), 19–51](https://doi.org/10.1016/j.tcs.2018.02.010) (not read; unverified).

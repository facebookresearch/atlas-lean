# Asynchronous single-choice subtyping is undecidable

Let $T$ and $S$ range over closed, finite binary session-type terms presented over a finite alphabet of labels. Write $\le$ for [asynchronous subtyping of binary session types](asynchronous-subtyping-of-binary-session-types.md). Let $T^{\mathsf{out}}$ be the class of types whose output selections all have exactly one label, and let $T^{\mathsf{in}}$ be the class of types whose input branchings all have exactly one label. Write $\mathit{NOINF}$ for the class of types satisfying the following syntactic condition: for every recursive subterm $\mu t.R$, every occurrence bound by that binder lies below an input branching within $R$. In particular, a binder with no bound occurrences satisfies the condition. The asynchronous single-choice relation is

$$
\le_{\mathsf{sc}}\;=\;\le\;\cap\;(T^{\mathsf{out}}\times T^{\mathsf{in}})\;\cap\;(\mathit{NOINF}\times\mathit{NOINF}).
$$

**Theorem.** There is no decider that, given finite descriptions of $T$ and $S$, determines whether $T\le_{\mathsf{sc}}S$. This holds even when inputs are promised to satisfy $T\in T^{\mathsf{out}}\cap\mathit{NOINF}$ and $S\in T^{\mathsf{in}}\cap\mathit{NOINF}$. A decider is a deterministic Turing machine that halts with the correct yes or no answer on every valid input, using the decision convention in [Queue-machine acceptance](queue-machine-acceptance.md).

## Depends on

- [Asynchronous subtyping of binary session types](asynchronous-subtyping-of-binary-session-types.md)
- [Queue-machine acceptance](queue-machine-acceptance.md)

## Proof depends on

- [Queue-machine session-type encoding](queue-machine-session-type-encoding.md)
- [Queue-machine acceptance is undecidable](queue-machine-acceptance-undecidable.md)

## Proof

Given a queue machine $M$ with start state $s$, queue alphabet $\Gamma$, initial end marker $\#$ and input word $x$, use the encoding to form the control type $T=E(s,\varnothing)$ and the queue type $S=U(x\#)$. The control type selects only singleton outputs, the queue type offers only singleton input branchings, and each recursive return on either side passes through an input branching. The construction therefore gives pairs in the promised fragment.

At the start of a simulated machine step, the left type is the control continuation for the current state $q$, and the right type presents the current queue word. If that word is $aw$, with head symbol $a$ and remaining word $w$, the right side's singleton input on $a$ selects the $a$ branch of the left side. If the transition from $q$ on $a$ enters state $r$ and appends the word $v$, the left side then selects the symbols of $v$ in order. For each such symbol $b$, the right side matches the selection at the recursive tail of its queue encoding, after unfolding it if necessary. Output anticipation preserves the pending input prefix and replaces the selected tail branch by a fresh input on $b$ followed by the same recursive tail. After these selections the next control continuation is for $r$ and the right side presents $wv$. If $v$ is empty the input match alone takes the simulation to the next state.

If $M$ accepts, these forced matches reach the empty queue. The control at that point requires an input after unfolding, whereas $U(\varepsilon)$, the encoding of the empty word $\varepsilon$, exposes an output selection. The input rule cannot match this pair, so the initial types are not related. If $M$ does not accept, its run is infinite because its transition table is total on nonempty queues. Take the relation containing the actual control and queue continuations at each step of that run, together with the pairs after unfolding the control and after each matched input or output. Each subtyping clause has the next required pair in the relation; the pair after the last action of one machine step is the entry pair for the next. This gives an asynchronous subtyping relation containing $(T,S)$.

Thus $M$ accepts $x$ exactly when $T\not\le_{\mathsf{sc}}S$. A subtyping decider would decide queue-machine acceptance by constructing this pair and reversing its answer.

## Remarks

The relation is not reflexive on all binary session types. For distinct labels $a$ and $b$, the type $\&\{a:\mathbf{end},b:\mathbf{end}\}$ cannot occur on the right of a single-choice pair because its input branching has two labels.

## Sources

- Mario Bravetti, Marco Carbone and Gianluigi Zavattaro, “Undecidability of asynchronous session subtyping,” *Information and Computation* 256 (2017), 300–320, <https://doi.org/10.1016/j.ic.2017.07.010>. [Open version, arXiv:1611.05026v3](https://arxiv.org/pdf/1611.05026v3), Definitions 3.1–3.4 (p. 10), Lemma 3.1 (p. 15), Theorem 3.1 (p. 16), and Corollary 3.1 (p. 17).

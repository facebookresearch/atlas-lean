# From bounded queue runs to bounded asynchronous subtyping

Let $M=(Q,\Sigma,\Gamma,\#,s,\delta)$ be a queue machine and $x\in\Sigma^*$. Use the symbols of $\Gamma$ as labels. For a word $w$, write $!w.R$ for the sequence of singleton selections of its letters in order, followed by $R$, and $?w.R$ for the corresponding singleton branchings. Either prefix is empty for the empty word.

For the control, use a variable $t_q$ for each state $q$. Given $D\subseteq Q$, set $C(q,D)=t_q$ if $q\in D$. Otherwise, writing $\delta(q,a)=(r_a,v_a)$ for each $a\in\Gamma$, set

$$
C(q,D)=\mu t_q.\,\&\{a: {!v_a}.C(r_a,D\cup\{q\})\}_{a\in\Gamma}.
$$

For the queue, use

$$
B(w) = {?w}.\bigl(\mu t.\,\oplus\{a:\&\{a:t\}\}_{a\in\Gamma}\bigr).
$$

**Theorem.** The map sending $(M,x)$ to $(C(s,\varnothing), B(x\#))$ is a mapping reduction:

$$
M \text{ has bounded non-termination on } x
\quad\Longleftrightarrow\quad C(s,\varnothing)\le_{\mathsf{bound}} B(x\#).
$$

The left type is single-out and the right type single-in. In both, each occurrence of a recursion variable lies under an input branching within its binder. The reduction uses the natural-number codes of the two problems, with state numbers as control variable names and $0$ as the queue variable name. It is total, sending invalid source codes to the invalid target code $0$.

## Depends on

- [Bounded non-termination of a queue machine](bounded-queue-runs.md)
- [Asynchronous subtyping of binary session types](asynchronous-subtyping-of-binary-session-types.md)
- [Bounds on output anticipation in asynchronous subtyping](anticipation-bounds.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

None.

## Expansion

The proof of Theorem 4.5 in Appendix C.1 (pp. 75–76) uses three steps that have no page yet; the undecidability conclusion of [Asynchronous single-choice subtyping is undecidable](asynchronous-single-choice-subtyping-undecidable.md) is not one of them.

- **One step preserves subtyping.** If $(q,w)$ steps to $(q',w')$ and the type of $q$ is an asynchronous subtype of the type of $w$, the same holds for $q'$ and $w'$ (the preliminary result in the proof of Theorem 4.5; Lemma 3.1 of the single-choice paper for its relation).
- **The empty queue is an obstruction.** The type of a control state, once unfolded, starts with an input branching, while the type of the empty queue starts with a selection, so the first is never a subtype of the second. With the previous step, subtyping of the initial pair rules out termination (only if part of Theorem 3.1 of the single-choice paper).
- **An infinite run gives a simulation.** On an infinite run, the relation built from the reachable configurations in Appendix C.1 is an asynchronous subtyping relation (if part of the same Theorem 3.1), and a bound on the queue lengths bounds the depth of its input contexts. If the queue lengths are unbounded, no single bound on the context depth suffices.

A good expansion adds pages stating these steps for the encodings above and links them under `## Proof depends on`.

## Sources

- Mario Bravetti, Marco Carbone and Gianluigi Zavattaro, *On the Boundary between Decidability and Undecidability of Asynchronous Session Subtyping*, [author's accepted manuscript](https://cris.unibo.it/handle/11585/620965) and [arXiv:1703.00659v3](https://arxiv.org/pdf/1703.00659v3), Section 4.2, Definition 4.2 and Figure 3 (encoding), Theorem 4.5 (equivalence), pp. 32–34, and Appendix C.1, pp. 75–76. The coding of names and invalid inputs is local to this formulation. Publisher edition: [*Theoretical Computer Science* 722 (2018), 19–51](https://doi.org/10.1016/j.tcs.2018.02.010) (not read; unverified).
- Mario Bravetti, Marco Carbone and Gianluigi Zavattaro, *Undecidability of Asynchronous Session Subtyping*, [arXiv:1611.05026v3](https://arxiv.org/pdf/1611.05026v3), Definitions 3.1 to 3.4 and 3.7 to 3.8, discussion after Figure 3, Lemma 3.1 and Theorem 3.1 (single-choice restrictions and the simulation used in Appendix C.1). Publisher edition: [*Information and Computation* 256 (2017), 300–320](https://doi.org/10.1016/j.ic.2017.07.010) (not read; unverified).

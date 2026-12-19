# Subtyping test with a fixed anticipation bound

Fix $k\in\mathbb N$. A test state consists of two closed guarded types $T,S$ and a set $H$ of recorded pairs, initially empty. Explore all successor states. A pair in $H$ succeeds immediately, before any other rule applies. For an unrecorded pair use these rules:

- If $T$ starts with a recursion binder, record $(T,S)$ and unfold that binder once. If $T$ is termination or a branching and $S$ starts with a binder, record the pair and unfold that binder on the right instead.
- Two termination types succeed. For two branchings, require every label on the right to occur on the left. Continue with the corresponding continuations for each label on the right.
- For a selection on the left, first expose the selections on the right as specified below. When $S$ is an input context filled by selections, require its depth to be at most $k$, every left label to occur in every filling selection and, for a nontrivial context, each left continuation to contain a branching. For each left label, continue with its left continuation and the same context filled with the matching right continuations.

A step keeps $H$ unless it explicitly records a pair, in which case it adds that pair. A failed requirement or absence of an applicable rule is an error.

**Exposing selections.** Compute $d(S)$ as follows: a selection gives zero, a branching takes the maximum over its continuations, termination gives an undefined value, and $d(\mu t.R)=1+d(R[\mathbf{end}/t])$. Undefined values propagate. If $d(S)$ is undefined, report an error. For $d(S)>0$, record the pair and take a step replacing $S$ by $d(S)$ rounds of unfolding, except that a selection and everything below it stay unchanged. If $d(S)=0$, then $S$ is an input context filled by selections, and the context test above applies directly.

## Depends on

- [Asynchronous subtyping of binary session types](asynchronous-subtyping-of-binary-session-types.md)
- [Bounds on output anticipation in asynchronous subtyping](anticipation-bounds.md)

## Proof depends on

None.

## Sources

- Mario Bravetti, Marco Carbone and Gianluigi Zavattaro, *On the Boundary between Decidability and Undecidability of Asynchronous Session Subtyping*, [author's accepted manuscript](https://cris.unibo.it/handle/11585/620965) and [arXiv:1703.00659v3](https://arxiv.org/pdf/1703.00659v3), Definitions 3.1 and 3.2 (output unfolding), Section 3.1 and Figure 2 (test states, priority and transitions), Section 3.2 (restriction on the output rule), pp. 18–22. Publisher edition: [*Theoretical Computer Science* 722 (2018), 19–51](https://doi.org/10.1016/j.tcs.2018.02.010) (not read; unverified).

# Bounds on output anticipation in asynchronous subtyping

Use finite binary session types with nonempty choices and pairwise distinct labels at each choice. The types must be closed, and every occurrence bound by $\mu t.R$ must lie under a selection or branching in $R$. A type is **single-out** if every selection has one label, and **single-in** if every branching has one label.

Fix a natural number $k$, possibly zero. Write $T \le_k S$ if some relation containing $(T,S)$ satisfies the four clauses of [Asynchronous subtyping of binary session types](asynchronous-subtyping-of-binary-session-types.md) with both of these extra requirements in the output clause, at **every** pair in the relation:

- The well-formed input context $\mathcal A$ used to match the output has at most $k$ nested input branchings along any path.
- Unless $\mathcal A$ is just a hole, each continuation of the selection on the left contains an input branching (the no-orphan-message condition).

At $k=0$ only the hole is available, the synchronous case. **Bounded asynchronous subtyping** means

$$
T \le_{\mathsf{bound}} S \quad\Longleftrightarrow\quad
\exists k \in \mathbb N,\ T \le_k S.
$$

**Input convention.** Code the ordered pair by a natural number whose binary expansion is a leading $1$ followed by the two terms in prefix order. Each field $n$ is written as $n$ ones followed by a zero. Use tags $0,1,2,3,4$ for termination, variable, binder, selection and branching respectively. A variable carries its natural-number name; a binder carries its name and body, with the nearest matching binder in scope. A choice carries its arity and then its label and continuation pairs in increasing order of natural-number labels. There is no common alphabet size bound across instances. Reject invalid codes, including zero, trailing data and failures of closure or guarding.

## Depends on

- [Asynchronous subtyping of binary session types](asynchronous-subtyping-of-binary-session-types.md)

## Proof depends on

None.

## Sources

- Mario Bravetti, Marco Carbone and Gianluigi Zavattaro, *On the Boundary between Decidability and Undecidability of Asynchronous Session Subtyping*, [author's accepted manuscript](https://cris.unibo.it/handle/11585/620965) and [arXiv:1703.00659v3](https://arxiv.org/pdf/1703.00659v3), Definitions 2.1 to 2.4 (syntax, guarding, unfolding, contexts and simulation), 2.11 and 2.12 (the two bounds), pp. 11–13 and 16–17. The binary format is an input convention here. Publisher edition: [*Theoretical Computer Science* 722 (2018), 19–51](https://doi.org/10.1016/j.tcs.2018.02.010) (not read; unverified).

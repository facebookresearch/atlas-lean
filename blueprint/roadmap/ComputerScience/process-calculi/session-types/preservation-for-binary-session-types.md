# Preservation for binary session types

This page concerns Vasconcelos's calculus for binary sessions. In this calculus processes communicate over channels with two ends, typed by linear and unrestricted session types. The question is whether the typing of a process survives a reduction step of that process.

Vasconcelos's calculus for binary sessions works as follows.
- **Processes** are $0$, parallel composition, $(\nu xy)P$, conditionals, output $x\, v.P$, input $q\, x(y).P$ (linear or replicated), selection $x \triangleleft l.P$ and branching $x \triangleright \{l_i : P_i\}_{i \in I}$.
- **Channels.** The binder $(\nu xy)P$ creates a channel with two ends, the *co-variables* $x$ and $y$.
- **Reduction.** An output on one end meets an input on its co-variable, and a selection $x \triangleleft l_j$ meets a branching $y \triangleright \{l_i : P_i\}$ with $j \in I$. We write $P \to Q$ when $P$ reduces to $Q$ in one step.

**Types** are given by:
- $T ::= \mathrm{bool} \mid \mathrm{end} \mid q\, p$, with qualifiers $q \in \{\mathrm{lin}, \mathrm{un}\}$;
- pretypes $p ::= {?T.U} \mid {!T.U} \mid \&\{l_i : T_i\} \mid \oplus\{l_i : T_i\}$, for receiving, sending, external choice and internal choice;
- recursive types $\mu a.T$, taken up to unfolding.

*Duality* $\overline{T}$ swaps $!$ with $?$ and $\oplus$ with $\&$ and keeps $\overline{\mathrm{end}} = \mathrm{end}$. It is undefined on $\mathrm{bool}$.

A *typing context* $\Gamma$ assigns types to variables. The judgment $\Gamma \vdash P$ says that the typing rules derive that the process $P$ is typable under $\Gamma$. The typing rules work as follows:
- *context split* $\Gamma_1 \circ \Gamma_2$ divides the linear assumptions between parallel threads, while unrestricted ones are shared;
- the base cases require the remaining context to be unrestricted, so linear channels cannot be discarded;
- input and output *update* the type of the channel end to its continuation;
- the restriction rule types $(\nu xy)P$ by giving $x$ and $y$ dual types $T$ and $\overline{T}$.

**Theorem.** If $\Gamma \vdash P$ and $P \to Q$, then $\Gamma \vdash Q$.

**Proof outline.** Preservation is proved by induction on the reduction, using these properties: context split; unrestricted weakening; strengthening; preservation under structural congruence; inversion; and a substitution lemma for linear and unrestricted values. In the communication case, duality of the types of $x$ and $y$ makes the continuations dual again.

## Background

- [Subject reduction for endpoint typing](subject-reduction-for-endpoint-typing/README.md)
- [Finite binary sessions](finite-binary-sessions/README.md)

## Sources

- V. T. Vasconcelos, "Fundamentals of session types", *Information and Computation* 217:52–70, 2012, <https://www.di.fc.ul.pt/~vv/papers/vasconcelos_fundamental-sessions.pdf>: Section 7, Theorem 7.2 (preservation).

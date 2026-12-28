# Failures-divergences semantics of the CSP operators

Fix a set $\Sigma$ of ordinary events and a termination signal $\checkmark\notin\Sigma$. Write $E=\Sigma\cup\{\checkmark\}$ and let $W$ consist of the finite words over $\Sigma$ with or without a final $\checkmark$. Write $\epsilon$ for the empty word, $\langle a\rangle$ for a single event and $st$ for concatenation. Trace variables range over $W$, and only concatenations in $W$ are admitted. Refusal sets $X,Y,Z$ range over $\mathcal P(E)$.

Let $P,Q$ range over terms of the core grammar in [The operational semantics of CSP](csp-operational-semantics.md). The environment $\rho$ assigns each process identifier a pair in $\mathcal N$, the space specified by F1–F4 and D1–D3 in [The failures-divergences model of CSP](the-failures-divergences-model.md). Write

$$
S_N[\![P]\!]\rho=(F_P,D_P),\qquad
T_P=\{s\in W\mid \exists X,\ (s,X)\in F_P\}.
$$

Here $F_P$ records failures including those due to divergence, $D_P$ records divergences and $T_P$ is the resulting set of traces. All operands use the same environment unless a binding changes. For $D\subseteq W$ put $B(D)=D\times\mathcal P(E)$, the failures allowing every refusal on each trace in $D$.

**Identifiers and constants.** The value of an identifier $p$ is $\rho(p)$. Both $STOP$ and $SKIP$ have empty divergence set. Their failures are

$$
\begin{aligned}
F_{STOP}&=\{\epsilon\}\times\mathcal P(E),\\
F_{SKIP}&=(\{\epsilon\}\times\mathcal P(\Sigma))
\cup (\{\langle\checkmark\rangle\}\times\mathcal P(E)).
\end{aligned}
$$

**Prefix.** For $L=e\to P$, let $A=\mathrm{comms}(e)\subseteq\Sigma$ be the set of events offered by $e$. For $a\in A$, the continuation $P_a=\mathrm{subs}(a,e,P)$ substitutes the corresponding parts of $a$ for the variables bound by $e$ in $P$. For $a\to P$ use $A=\{a\}$ and $P_a=P$; for $?x:A\to P$ use $P_a=P[a/x]$.

$$
\begin{aligned}
D_L&=\{\langle a\rangle s\mid a\in A,\ s\in D_{P_a}\},\\
F_L&=\{(\epsilon,X)\mid X\cap A=\emptyset\}\\
&\quad\cup\{(\langle a\rangle s,X)\mid a\in A,\ (s,X)\in F_{P_a}\}.
\end{aligned}
$$

**Nondeterministic choice.** For $L=\mathop{\sqcap} S$ with $S$ a nonempty set of terms, take $D_L=\bigcup_{P\in S} D_P$ and $F_L=\bigcup_{P\in S} F_P$. For $P\sqcap Q$ use $S=\{P,Q\}$.

**External choice.** For $L=P\mathbin{\Box}Q$ set $D_L=D_P\cup D_Q$ and

$$
\begin{aligned}
F_L&=\{(s,X)\in F_P\cup F_Q\mid s\ne\epsilon\}\\
&\quad\cup\{(\epsilon,X)\mid (\epsilon,X)\in F_P\cap F_Q\}\\
&\quad\cup\{(\epsilon,X)\mid \epsilon\in D_L\}\\
&\quad\cup\{(\epsilon,X)\mid X\subseteq\Sigma,\ \langle\checkmark\rangle\in T_P\cup T_Q\}.
\end{aligned}
$$

**Generalized parallel.** For $L=P\parallel_A Q$ with $A\subseteq\Sigma$, put $C=A\cup\{\checkmark\}$. Use the merge $s\parallel_A t$ of [Trace semantics of the CSP operators](trace-semantics-of-the-csp-operators.md). Each merge consumes both words in order. Each output event in $C$ consumes matching events from both words at once; each other event consumes one matching event from just one word.

$$
\begin{aligned}
D_L&=\{uv\mid u\in\Sigma^*,\ v\in W,\ \exists s\in T_P,\ t\in T_Q,\\
&\qquad u\in s\parallel_A t\ \land\ (s\in D_P\lor t\in D_Q)\},\\
F_L&=B(D_L)\cup\{(u,Y\cup Z)\mid Y\setminus C=Z\setminus C,\\
&\qquad \exists s,t,\ (s,Y)\in F_P\ \land\ (t,Z)\in F_Q\ \land\ u\in s\parallel_A t\}.
\end{aligned}
$$

**Hiding.** For $L=P\setminus A$ with $A\subseteq\Sigma$, write $h_A$ for deletion of all events in $A$ from a finite or infinite word. Write $\Sigma^\omega$ for the infinite sequences of ordinary events.

$$
\begin{aligned}
D_L&=\{h_A(s)t\mid s\in D_P,\ t\in W\}\\
&\quad\cup\{h_A(w)t\mid w\in\Sigma^\omega,\ h_A(w)\in\Sigma^*,\ t\in W,\\
&\qquad\text{every finite prefix of }w\text{ lies in }T_P\},\\
F_L&=B(D_L)\cup\{(h_A(s),Y)\mid(s,Y\cup A)\in F_P\}.
\end{aligned}
$$

**Renaming.** For $L=P[\![R]\!]$ use the core grammar's relation $R\subseteq\Sigma\times\Sigma$ with domain $\Sigma$. Put $H=R\cup\{(\checkmark,\checkmark)\}$. Write $s\mathrel{H}u$ when the words have equal length and corresponding events are related by $H$, and put $H^{-1}(X)=\{a\in E\mid\exists b\in X,\ (a,b)\in H\}$.

$$
\begin{aligned}
D_L&=\{ut\mid t\in W,\ \exists s\in D_P\cap\Sigma^*,\ s\mathrel{H}u\},\\
F_L&=B(D_L)\cup\{(u,X)\mid \exists s,\ s\mathrel{H}u\ \land\ (s,H^{-1}(X))\in F_P\}.
\end{aligned}
$$

**Sequential composition.** For $L=P;Q$ put

$$
\begin{aligned}
D_L&=D_P\cup\{st\mid s\langle\checkmark\rangle\in T_P,\ t\in D_Q\},\\
F_L&=B(D_L)\cup\{(s,X)\mid s\in\Sigma^*,\ (s,X\cup\{\checkmark\})\in F_P\}\\
&\quad\cup\{(st,X)\mid s\langle\checkmark\rangle\in T_P,\ (t,X)\in F_Q\}.
\end{aligned}
$$

**Recursion.** The value of $\mu p.P$ is the least fixed point in $\mathcal N$ of the map

$$
U\longmapsto S_N[\![P]\!]\rho[p\mapsto U],
$$

where the update changes only the value of $p$. Least is with respect to failures-divergences refinement $\sqsubseteq_{FD}$, which orders both components by reverse inclusion.

## Depends on

- [The operational semantics of CSP](csp-operational-semantics.md)
- [The failures-divergences model of CSP](the-failures-divergences-model.md)
- [Trace semantics of the CSP operators](trace-semantics-of-the-csp-operators.md)

## Sources

- A. W. Roscoe, *The Theory and Practice of Concurrency*, Prentice Hall, 1997, [author's 2005 revision](https://www.cs.ox.ac.uk/bill.roscoe/publications/68b.pdf), §8.3.1, pp. 196–197 (observations and order), §8.3.2, pp. 201–207 (operator clauses and fixed point), and §9.4, pp. 243–244 and 246 (environments and recursion).
- Same edition, §2.4, pp. 69–70 and §6.4, pp. 147–148 (parallel traces and termination), §3.2.3, pp. 89–90 (renaming relations), and §7.3, pp. 163–164 (prefix data and substitution).

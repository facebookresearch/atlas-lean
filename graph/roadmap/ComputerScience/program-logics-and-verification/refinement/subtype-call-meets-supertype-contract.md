# A subtype call meets the supertype contract

**Theorem (call-specific consequence of Liskov and Wing, Section 5.2.2).** Let $m_S$ be a method of subtype $S$ corresponding to a method $m_T$ of supertype $T$. For $U$ equal to $S$ or $T$, a receiver value is legal if it satisfies the invariant $I_U$. Write $P_U(v;a)$ for the precondition of $m_U$ and $Q_U(v,w;a,o)$ for its postcondition, including its restriction on what may change. Here $v,w$ are the initial and final receiver values, $a$ is the argument and other initial-state data, and $o$ is the remaining outcome data, including any result or signaled exception. Let $A$ map every legal $S$ receiver value to a legal $T$ receiver value.

Assume the two methods take the same number of arguments, every $T$ parameter type is equal to or a subtype of the corresponding $S$ parameter type, and every exception declared by $m_S$ is declared by $m_T$. Either neither method declares a result or both do, with the $S$ result type equal to or a subtype of the $T$ result type. For legal $S$ receiver values $v,w$ and applicable call data viewed in the respective declared types, assume the call-site checks

$$
P_T(A(v);a) \Rightarrow P_S(v;a),
$$

$$
P_T(A(v);a) \wedge Q_S(v,w;a,o) \Rightarrow Q_T(A(v),A(w);a,o).
$$

Assume the implementation of $m_S$ conforms to its declared signature and that, on a legal initial receiver value satisfying its precondition, every terminating execution leaves a legal receiver value and satisfies its postcondition. Then a call on a legal initial subtype receiver value $v$ (so $I_S(v)$ holds and $A(v)$ is defined), with arguments allowed by $m_T$ and with $P_T(A(v);a)$ true, is admissible for $m_S$. Every terminating execution of that call has an outcome allowed by $m_T$'s signature and satisfies $m_T$'s postcondition at the abstract initial and final receiver values.

**Proof.** The arity check and argument-type contravariance let $m_S$ accept the arguments of the supertype call. Since $v$ is legal, $A(v)$ is defined and the pre-condition check takes $P_T(A(v);a)$ to $P_S(v;a)$. The legality of $v$ and the truth of $P_S(v;a)$ allow us to apply the implementation assumption: if the call terminates at receiver value $w$ with remaining outcome data $o$, then $Q_S(v,w;a,o)$ holds and $w$ is legal, so $A(w)$ is defined. The result-type and exception checks make any returned result or signaled exception admissible for $m_T$. Since both $v$ and $w$ are legal, the post-condition check applies to $P_T(A(v);a)$ and $Q_S(v,w;a,o)$ and gives $Q_T(A(v),A(w);a,o)$.

This is a partial-correctness claim about an individual call. It neither guarantees termination nor uses the separate theory-containment argument for invariant and history properties.

## Depends on

- [Liskov–Wing method matching at a call site](liskov-wing-method-matching-at-a-call-site.md)

## Sources

- B. H. Liskov and J. M. Wing, "A behavioral notion of subtyping", *ACM Transactions on Programming Languages and Systems* 16(6):1811–1841, 1994, <https://www.cs.cmu.edu/~wing/publications/LiskovWing94.pdf>: p. 1820 for the obligation that each method preserve the invariant, Figure 4 (p. 1823) for the signature and method rules, and Section 5.2.2 (pp. 1823–1824) for the call-specific justification.

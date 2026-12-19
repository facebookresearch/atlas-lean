# Liskov–Wing method matching at a call site

**Definition (call-site checks derived from Liskov and Wing's signature and method rules).** Let $S$ and $T$ be the subtype and supertype being compared. For $U$ equal to $S$ or $T$, let $V_U$ be its receiver value space and let $I_U$ be its invariant. A value $v$ in $V_U$ is legal if $I_U(v)$ holds. The receiver abstraction $A$ is a partial function from $V_S$ to $V_T$ defined on every legal $S$-value and mapping it to a legal $T$-value. It need not be defined elsewhere or be onto. The method renaming $R$ assigns each matched subtype method its supertype name; write $R(m_S)=m_T$ for the pair being checked.

The signature check requires the same number of arguments, with each $T$ parameter type equal to or a subtype of the matching $S$ parameter type. Either neither method declares a result or both do, in which case the $S$ result type must equal or be a subtype of the $T$ result type. Every exception declared by $m_S$ must also be declared by $m_T$.

Write $P_U(v;a)$ for the precondition of $m_U$ and $Q_U(v,w;a,o)$ for its postcondition, including its restriction on what may change. Here $v$ and $w$ are the initial and final receiver values, $a$ denotes the arguments and other initial-state data used by the predicates, and $o$ denotes the remaining outcome data, including any result or signaled exception and any other final-state data used by the postcondition. The predicates are compared on the same call data in their declared type views, with the receiver values sent through $A$ in the $T$ predicates. The following checks are sufficient at a call site. For every legal $S$ receiver value $v$ and applicable input data $a$, require

$$
P_T(A(v);a) \Rightarrow P_S(v;a).
$$

For every pair of legal $S$ receiver values $v,w$ and applicable call data, require

$$
P_T(A(v);a) \wedge Q_S(v,w;a,o) \Rightarrow Q_T(A(v),A(w);a,o).
$$

Figure 4 states the post-condition rule without the antecedent conjunct $P_T(A(v);a)$, so its rule implies the weaker second check above. The call theorem uses only this weaker check, since it starts with a call admitted by the supertype precondition. These checks concern one corresponding method pair, not the full subtype relation.

## Sources

- B. H. Liskov and J. M. Wing, "A behavioral notion of subtyping", *ACM Transactions on Programming Languages and Systems* 16(6):1811–1841, 1994, <https://www.cs.cmu.edu/~wing/publications/LiskovWing94.pdf>: Figure 3 (p. 1821) for the requires, modifies, and ensures clauses; Section 5.2.1 (pp. 1822–1823) and Figure 4 (p. 1823) for the abstraction, renaming, signature, exception, and method rules.

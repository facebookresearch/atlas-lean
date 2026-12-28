# The System F environment of a constraint system

For $A=\{e_1,\ldots,e_\ell\}$ on $a_1,\ldots,a_n$, take $U,S,P,E$ and the
distinguished variables $\iota,q$ from
[System F types for positive integer constraints](positive-constraint-types.md).
Write $[B_1,\ldots,B_k]\Rightarrow T$ for
$B_1\to\cdots\to B_k\to T$, with value $T$ for an empty list.

The environment $\Delta_A$ assigns the following six types to six distinct term
variables. First take $U(\iota)$ and $P(\iota,\iota,\iota)$. The third type is

$$
\forall X.\, U(X) \to
  (\forall Y.\, [U(Y), S(X,\iota,Y), P(Y,\iota,Y)]\Rightarrow q) \to q.
$$

For the next two types abbreviate $[U(X),U(Y),U(Z),U(H),U(K)]$ by $L$,
with $L\Rightarrow T$ denoting the same arrow construction. The types are

$$
\begin{aligned}
\forall X Y Z H K.\, L\Rightarrow {}& (S(X,Y,Z)\to S(Y,\iota,H)\to S(Z,\iota,K)\\
 &\qquad\to (S(X,H,K)\to q)\to q),\\
\forall X Y Z H K.\, L\Rightarrow {}& (P(X,Y,Z)\to S(Y,\iota,H)\to S(Z,X,K)\\
 &\qquad\to (P(X,H,K)\to q)\to q).
\end{aligned}
$$

The last type binds exactly the variables of the system:

$$
\forall a_1\ldots a_n.\,
[U(a_1),\ldots,U(a_n),E(e_1),\ldots,E(e_\ell)]\Rightarrow q.
$$

An empty quantifier block is omitted.

## Depends on

- [System F types for positive integer constraints](positive-constraint-types.md)
- [Scoped types of pure System F](../scoped-pure-system-f/ty.md)
- [Term variable contexts of System F](../scoped-pure-system-f/ctx.md)

## Proof depends on

None.

## Sources

- A. Dudenhefner and J. Rehof, [*A Simpler Undecidability Proof for System F Inhabitation*](https://drops.dagstuhl.de/storage/00lipics/lipics-vol130-types2018/LIPIcs.TYPES.2018.2/LIPIcs.TYPES.2018.2.pdf), TYPES 2018, LIPIcs 130 (2019), §3, Definitions 13–14, pp. 2:4–2:5, for the six assumptions. The scope of the inner quantifier in the third type follows the explanation after Definition 14 and the term in Lemma 16, p. 2:5.

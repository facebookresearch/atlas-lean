# System F types for positive integer constraints

Let $A = \{e_1,\ldots,e_\ell\}$ be a finite system on variables
$V = \{a_1,\ldots,a_n\}$. Each equation has one of the forms $a=1$, $a=b+c$,
$a=b\cdot c$, with $a,b,c$ in $V$, not necessarily distinct. A solution assigns
**positive** integers to the variables so that all the equations hold.
An empty system imposes no conditions.

Use pairwise distinct type variables $d,u,s,p,q,r_1,r_2,r_3,\iota$ and, for each
member of $V$, a further type variable written with the same name as that member;
these $n$ variables are pairwise distinct and differ from the nine above.
Here $\iota$ represents one and $q$ is the goal. For types $X,Y,Z$, put
$D(X)=X\to d$ and, associating arrows to the right, define

$$
\begin{aligned}
U(X) &= (D(X)\to r_1)\to(X\to r_2)\to u,\\
S(X,Y,Z) &= (D(X)\to r_1)\to(D(Y)\to r_2)\to(D(Z)\to r_3)\to s,\\
P(X,Y,Z) &= (D(X)\to r_1)\to(D(Y)\to r_2)\to(D(Z)\to r_3)\to p.
\end{aligned}
$$

The type $E(e)$ representing a constraint $e$ is given by

$$
E(a=1)=P(\iota,\iota,a),\qquad
E(a=b+c)=S(b,c,a),\qquad
E(a=b\cdot c)=P(b,c,a).
$$

## Depends on

- [Scoped types of pure System F](../scoped-pure-system-f/ty.md)
- [Curry-style System F](curry-style-system-f.md)

## Proof depends on

None.

## Sources

- A. Dudenhefner and J. Rehof, [*A Simpler Undecidability Proof for System F Inhabitation*](https://drops.dagstuhl.de/storage/00lipics/lipics-vol130-types2018/LIPIcs.TYPES.2018.2/LIPIcs.TYPES.2018.2.pdf), TYPES 2018, LIPIcs 130 (2019), §3, pp. 2:3–2:4: positive integer convention and Problem 9 for the systems and solutions, Definitions 11–12 for the types and translation, with the distinguished type variables renamed.

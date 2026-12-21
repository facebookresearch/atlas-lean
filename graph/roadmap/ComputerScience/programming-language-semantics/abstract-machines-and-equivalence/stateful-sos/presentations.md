# Primitive recursive presentations of stateful SOS

A primitive recursive specification presents the rules by a total primitive recursive function. Given an operation symbol and a trigger, it returns the output state and either a stop marker or the target term of the conclusion. It need not enumerate a finite set of rules.

Fix the following coding convention for the finite strings in this decision problem. Codes are natural numbers written in binary, least significant bit first, with no trailing zero bit and the empty string for zero. Write $P(a,b)$ for $b^2+a$ if $a<b$, and $a^2+a+b$ otherwise. The map $(a,b)\mapsto P(a,b)$ is a bijection from $\mathbb N\times\mathbb N$ to $\mathbb N$, so its two projections and the recursion clause below define total functions. A list has code $0$ if empty and $1+P(a,b)$ if its first entry is $a$ and its tail has code $b$. Brackets denote list codes, also for nested lists.

A primitive recursive definition is a finite tree for a function on natural numbers:

- $[0],[1],[2],[3]$ denote zero, successor and the first and second projections of $P$, respectively.
- If $F,G$ denote $f,g$, then $[4,F,G]$ denotes $x\mapsto P(f(x),g(x))$ and $[5,F,G]$ denotes $f\circ g$.
- $[6,F,G]$ denotes the function $h$ given by $h(P(z,0))=f(z)$ and $h(P(z,n+1))=g(P(z,P(n,h(P(z,n)))))$.

An input $[D,A,R]$ consists of three such definitions, also denoting their functions. The states are the numbers $s$ with $D(s)>0$. A symbol $f$ is present with arity $n$ if $A(f)=n+1$; zero means absent. The rule function $R$ takes

$$
[f,s,[[t_1,b_1],\ldots,[t_n,b_n]]],
$$

where $s$ is the input state, $t_j$ are the premise outputs and $b_j$ is $0$ for stopping or $1$ for continuing. Its result must be $[t]$ for a stop or $[t,q]$ for a continuation, with $t$ a state. Code $x_j,y_j$ by $[0,j],[1,j]$ and an application of $g$ by $[2,g,[q_1,\ldots,q_m]]$ with the codes of its $m$ arguments, including the empty list for a constant.

A valid presentation must give a legal conclusion on **every** trigger for each present symbol, respecting arities and the rule's variable restriction. Values elsewhere do not matter. Malformed codes and triples that violate this requirement are no-instances of both compositionality problems. This is a convention for the predicates, not a requirement to decide validity first.

## Depends on

- [Binary encoding of natural numbers](../../../../TheoryOfComputation/algebraic-complexity/integer-multiplication-in-time-o-n-log-n/encode-nat-binary.md)
- [Stateful SOS specifications and their transitions](specifications.md)
- [Terms of a first-order language](../../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/terms-of-a-first-order-language.md)

## Proof depends on

None.

## Sources

- S. Goncharov, S. Milius, L. Schröder, S. Tsampas and H. Urbat, [*Stateful Structural Operational Semantics*](https://doi.org/10.4230/LIPIcs.FSCD.2022.30), FSCD 2022, LIPIcs 228, article 30, Definitions 3.1–3.3 and §4.3, p. 30:13, before Theorem 4.12 (rule function on finite strings; the particular coding above is a convention here).
- Mathlib v4.36.0, [Computability.encodeNat](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/Encoding.lean#L80-L93) (binary digits), [Nat.pair, Nat.unpair and Nat.pairEquiv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Pairing.lean#L35-L74) (pairing, projections and the bijection) and [Nat.Primrec](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/Primrec/Basic.lean#L51-L67) (the seven constructors).

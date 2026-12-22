# Implication-detour contraction corresponds to beta contraction

Let $D$ be a labeled implicational derivation under an ambient list of declarations, and let $F(D)$ be its typed term. Match proof-tree positions with term positions by following the body at an introduction or abstraction, and following the major or minor premise at an elimination as the function or argument of an application, respectively. At any such position, a proof detour is present exactly when the corresponding subterm is a $\beta$-redex; if $D'$ is obtained by contracting the proof detour there, contracting the term at that position gives $F(D')$ up to renaming bound labels.

The proof detour is an implication elimination whose major premise introduces $A\to B$ by discharging label $x$ in a body derivation $P$ of $B$. If $Q$ is the minor premise deriving $A$, contraction replaces the detour by $P$ with a copy of $Q$ at each open leaf labeled $x$. Rename bound labels as necessary so that no open assumption in a copy is accidentally discharged. On terms, the matching contraction replaces $(\lambda x^A.\,F(P))\,F(Q)$ by $F(P)[F(Q)/x]$, substituting for the free occurrences of $x$ in $F(P)$ without capture. A derivation or term is normal when it has no position at which its respective contraction applies, so $D$ is normal exactly when $F(D)$ is normal.

## Depends on

- [From labeled implicational derivations to typed terms](labeled-derivation-to-term.md)
- [Implicational propositions](simply-typed-lambda-calculus-semantics-typing-normalization/curry-howard-correspondence-for-the-simply-typed/is-imp-prop.md)
- [Simple types as implicational propositions](simply-typed-lambda-calculus-semantics-typing-normalization/curry-howard-correspondence-for-the-simply-typed/to-prop.md)

## Proof depends on

None.

## Sources

- J.-Y. Girard, Y. Lafont and P. Taylor, Proofs and Types, Cambridge University Press (1989), 2003 web reprint, §2.2.2, p. 13; §3.4, p. 18; and §3.6, p. 20.

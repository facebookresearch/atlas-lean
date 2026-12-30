# Houdini returns the greatest inductive subset of its candidates

For a loop and finite family $C$ of candidate names, let $K$ be the exact round operator and $A_0=C$, $A_{n+1}=K(A_n)$. With $A_*=A_{|C|}$, the result has this contract:

$$
A_*\subseteq C,\qquad K(A_*)=A_*,\qquad
\forall B\subseteq C.\ K(B)=B\Rightarrow B\subseteq A_*.
$$

## Sources

- Cormac Flanagan, Rajeev Joshi and K. Rustan M. Leino, [*Annotation Inference for Modular Checkers*](https://rjoshi.org/bio/papers/IPL2001.pdf), *Information Processing Letters* (2001), §§1–2: the checker properties and specification (AA0)–(AA2) of the greatest valid subset of a finite candidate set.
- Işıl Dillig, [*Invariant Inference: Part II*](https://www.cs.utexas.edu/~isil/cs389L/houdini-6up.pdf), UT Austin CS 389L, slides 6–9 (“The Checking Algorithm” and “A Nice Property”), especially the maximal-subset argument on slide 9.

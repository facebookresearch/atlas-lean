# Completeness of canonical subtyping

In $F^\omega_{\cdot\cdot}$, write $\Gamma\vdash_{\mathrm d} A\le B:K$ for declarative subtyping of types $A,B$ at kind $K$ in context $\Gamma$. Write $\Delta\vdash_{\mathrm c} U\le V\Leftrightarrow J$ for checked canonical subtyping of normal types $U,V$ at normal kind $J$ in the normal context $\Delta$. Write $\operatorname{nf}(\Gamma)$ for the normalized context and $\operatorname{nf}(A)$, $\operatorname{nf}(B)$, and $\operatorname{nf}(K)$ for the normal forms computed relative to that context. These forms are $\beta$-normal and $\eta$-long.

**Lemma (Stucki–Giarrusso, Lemma 5.3(2)).** For every context $\Gamma$, types $A,B$, and kind $K$, if $\Gamma\vdash_{\mathrm d} A\le B:K$, then

$$
\operatorname{nf}(\Gamma)\vdash_{\mathrm c}
\operatorname{nf}(A)\le\operatorname{nf}(B)
\Leftrightarrow\operatorname{nf}(K).
$$

The premise supplies well-formedness; there is no requirement that the context be empty or that the interval bounds be consistent.

## Depends on

- [The calculus F-omega with type intervals](f-omega-with-type-intervals.md)

## Proof sketch

The checked subtyping implication is one part of a simultaneous completeness proof for the declarative judgments. Canonical hereditary substitution handles the normal forms of applications, including when applying a type operator creates a redex. Weak commutativity lets the proof account for declarative $\beta$- and $\eta$-conversion without adding conversion rules to the canonical judgment. The declarative validity conditions supply the well-formed premises needed in these cases.

## Sources

- Sandro Stucki and Paolo G. Giarrusso, *A Theory of Higher-Order Subtyping with Type Intervals*, 2021, [published article](https://doi.org/10.1145/3473574); [extended version](https://arxiv.org/pdf/2107.01883v1), §5.1.2, Lemma 5.3(2), p. 23, and Appendix D.3 for the full simultaneous completeness lemma and proof.
- Used in the statement: [Normalization and canonical judgments](https://arxiv.org/pdf/2107.01883v1), §§4–5 of the extended version
- Used in the proof: [Declarative validity and validity conditions](https://arxiv.org/pdf/2107.01883v1#page=13), §3.3, Lemma 3.1 and Appendix B.3
- Used in the proof: [Soundness and normality of normalization](https://arxiv.org/pdf/2107.01883v1#page=50), Lemma 4.3 and Lemma C.14, as used in Appendix C.2.3
- Used in the proof: [Weak commutativity for normalization and substitution](https://arxiv.org/pdf/2107.01883v1), §4.4
- Used in the proof: [Canonical hereditary substitution](https://arxiv.org/pdf/2107.01883v1#page=23), Lemma 5.2 and Appendix D.2, including functionality and admissible judgments for reducing applications

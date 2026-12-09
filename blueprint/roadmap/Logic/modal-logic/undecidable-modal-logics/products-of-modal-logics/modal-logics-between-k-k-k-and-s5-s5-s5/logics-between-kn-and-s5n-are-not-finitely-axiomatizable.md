# No normal modal logic between Kⁿ and S5ⁿ is finitely axiomatizable for n ≥ 3

Let $n \ge 3$ and let $L$ be a normal modal logic in the signature $\{0, \dots, n - 1\}$ with $\mathbf{K}^n \subseteq L \subseteq \mathbf{S5}^n$. Then $L$ is not finitely axiomatizable: there is no finite set $\Sigma$ of formulas such that $L$ is the least normal modal logic in this signature that contains $\Sigma$.

Here normal modal logics in a finite signature and finite axiomatizability are as on [Normal polymodal logic](../../completeness-undecidability/normal-polymodal-logic.md), with the boxes $\Box_0, \dots, \Box_{n-1}$ and the propositional variables $p_0, p_1, \dots$, and the product logics $\mathbf{K}^n$ and $\mathbf{S5}^n$ are as on [Products and commutators of modal logics](../products-and-commutators-of-modal-logics.md).

## Remarks

The source states: "Theorem 3. $L$ is not finitely axiomatizable." (p. 2), for "any set of $n$-modal formulas with $\mathbf{K}^n \subseteq L \subseteq \mathbf{S5}^n$" (p. 2), and: "Theorem 3 follows from Theorem 2, since if $L$ were finitely axiomatizable then there would be a recursive test for finite frames being frames for $L$." (p. 3).

Kurucz states: "THEOREM 25. Let $n \ge 3$ and let $L$ be any $n$-modal logic such that $\mathbf{K}^n \subseteq L \subseteq \mathbf{S5}^n$. Then $L$ is not finitely axiomatisable. Moreover, it is undecidable whether a finite $n$-frame is a frame for $L$." (Kurucz, p. 20), where "By an $n$-modal logic (or modal logic, for short) we mean any set $L$ of $\mathcal{ML}_n$-formulas that contains all valid formulas of classical propositional logic, the formulas (K) $\Box_i(p \to q) \to (\Box_i p \to \Box_i q)$, and is closed under the rules of Substitution, Modus Ponens and Necessitation, for $i = 1, \dots, n$", "given a set $\Sigma$ of $\mathcal{ML}_n$-formulas and an $n$-modal logic $L$, we say that $L$ is axiomatised by $\Sigma$, if $L$ is the smallest $n$-modal logic containing $\Sigma$" and "If $\Sigma$ can be chosen a recursive (or finite) subset of all $\mathcal{ML}_n$-formulas, then we say that $L$ is recursively (finitely) axiomatisable." (Kurucz, p. 3).

## Depends on

- [Normal polymodal logic](../../completeness-undecidability/normal-polymodal-logic.md)
- [Products and commutators of modal logics](../products-and-commutators-of-modal-logics.md)

## Proof depends on

- [It is undecidable whether a finite frame is a frame for a logic between Kⁿ and S5ⁿ](../frame-problem-for-logics-between-kn-and-s5n.md)

## Sources

- R. Hirsch, I. Hodkinson and A. Kurucz, "On modal logics between K × K × K and S5 × S5 × S5", *Journal of Symbolic Logic* 67(1), 2002, pp. 221–234, [doi:10.2178/jsl/1190150040](https://doi.org/10.2178/jsl/1190150040); read as the [authors' preprint](https://www.doc.ic.ac.uk/~imh/papers/k3undec.pdf), dated 12 September 2000, 13 pp., which does not carry the journal's page numbers; locators and quotes refer to that preprint: Section 1, Theorem 3, p. 2, and its derivation from Theorem 2, p. 3.
- A. Kurucz, "Combining modal logics", in P. Blackburn, J. van Benthem and F. Wolter (eds.), *Handbook of Modal Logic*, Studies in Logic and Practical Reasoning 3, Elsevier, 2007, pp. 869–924, [doi:10.1016/S1570-2464(07)80018-8](https://doi.org/10.1016/S1570-2464(07)80018-8); read as the [author's copy](https://kuag19.github.io/homepage/combi.pdf), 56 pp., which does not carry the Handbook's page numbers; locators give the section with its page range in the Handbook, then the page of that copy: Section 1 (Handbook pp. 869–872), p. 3 of the copy (modal logics and finite axiomatizability), and Section 3.3 (Handbook pp. 884–889), Theorem 25, p. 20 of the copy.

# Codd's theorem: safe-range calculus equals relational algebra

The safe-range relational calculus and the relational algebra have the same expressive power: for every
safe-range calculus query there is a relational algebra expression with the same answer on every
instance, and conversely. Moreover, every safe-range query is domain independent.

## Depends on

- [Relational calculus and domain independence](relational-calculus-and-domain-independence.md)

## Proof depends on

- [Translation of relational algebra into safe-range calculus](translation-of-relational-algebra-into-safe-range-calculus.md)
- [Relational algebra queries](../relational-algebra/expr.md)

## Expansion

- Prove that for every relational algebra expression $E$ whose schema is defined there is a safe-range calculus query $\varphi_E$, with the constants of $E$, such that $E(I)=\varphi_E(I)$ for every instance $I$ conforming to the schema ([Translation of relational algebra into safe-range calculus](translation-of-relational-algebra-into-safe-range-calculus.md)).
- Prove that the formula $\mathrm{SRNF}(\varphi)$ obtained from a calculus formula $\varphi$ by the safe-range normal form rewrite rules (renaming bound variables apart, replacing $\forall$ by $\neg\exists\neg$, removing $\to$ and $\leftrightarrow$, pushing negations down to atoms and existential quantifiers, and flattening $\wedge$, $\vee$ and $\exists$) is equivalent to $\varphi$ (stated without proof in Abiteboul, Hull and Vianu, 1995, Section 5.4, before Example 5.4.2).
- Define, for a safe-range formula $\varphi$ in SRNF, an occurrence of a subformula $\psi$ to be *self-contained* if its root is $\wedge$, or $\psi=\psi_1\vee\dots\vee\psi_n$ with $\mathrm{rr}(\psi)=\mathrm{rr}(\psi_1)=\dots=\mathrm{rr}(\psi_n)=\mathrm{free}(\psi)$, or $\psi=\exists\vec x\,\psi_1$ with $\mathrm{rr}(\psi)=\mathrm{free}(\psi_1)$, or $\psi=\neg\psi_1$ with $\mathrm{rr}(\psi)=\mathrm{free}(\psi_1)$; $\varphi$ is in *relational algebra normal form* (RANF) if every subformula occurrence is self-contained (Abiteboul, Hull and Vianu, 1995, Section 5.4, before Algorithm 5.4.7).
- Prove that every safe-range formula in SRNF is transformed by the rewrite rules push-into-or, push-into-quantifier and push-into-negated-quantifier of Algorithm 5.4.7 into an equivalent formula in RANF, and that the algorithm terminates (stated without proof in Abiteboul, Hull and Vianu, 1995, Section 5.4, Algorithm 5.4.7 and the paragraph after it).
- Prove that every formula in RANF can be put into modified RANF, in which each conjunction is binary and ordered so that each atom $x=y$ comes after a conjunct that restricts one of its variables, each negated atom $\neg\,x=y$ after conjuncts that restrict both, and each free variable of a conjunct $\neg\xi$ occurs in a preceding conjunct (stated without proof in Abiteboul, Hull and Vianu, 1995, Section 5.4, before Algorithm 5.4.8).
- Prove that if $q=\{x_1,\dots,x_n\mid\varphi\}$ is a safe-range query with $\varphi$ in modified RANF and $E_\varphi$ is the [relational algebra query](../relational-algebra/expr.md) that Algorithm 5.4.8 builds from $\varphi$, then $q_d(I)=E_\varphi(I)$ for every instance $I$ and every set $d$ with $\mathrm{adom}(q,I)\subseteq d\subseteq\mathbf{dom}$ (stated without proof in Abiteboul, Hull and Vianu, 1995, Section 5.4, Algorithm 5.4.8 and the proof of Theorem 5.4.6).

## Sources

- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995 (authors' web edition), Theorem 5.4.6. <http://webdam.inria.fr/Alice/pdfs/all.pdf>

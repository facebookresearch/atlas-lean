# Linear lambda calculus typing

## Splitting contexts

- [Split](split.md)
- [Wf](wf.md)
- [Perm](perm.md)
- [Wf left](wf-left.md)
- [Wf right](wf-right.md)
- [Wf append](wf-append.md)
- [Symm](symm.md)
- [Perm whole](perm-whole.md)
- [Perm left](perm-left.md)
- [Split append iff](split-append-iff.md)
- [Split nil left iff](split-nil-left-iff.md)
- [Disjoint](disjoint.md)
- [Dom eq](dom-eq.md)

## Types

- [Ty](ty.md)

## Terms

- [Term](term.md)
- [Open Rec](open-rec.md)
- [Open'](open.md)
- [Open₂](open-2.md)
- [LC](lc.md)
- [Multiplicative](multiplicative.md)
- [No Discard](no-discard.md)
- [Fv](fv.md)
- [Occ](occ.md)
- [Subst](subst.md)
- [Occ eq zero iff](occ-eq-zero-iff.md)
- [Subst fresh](subst-fresh.md)
- [Subst intro](subst-intro.md)
- [Open lc](open-lc.md)
- [Subst open](subst-open.md)
- [Subst open var](subst-open-var.md)
- [Subst lc](subst-lc.md)
- [Beta lc](beta-lc.md)
- [Case Pair lc open₂](case-pair-lc-open.md)
- [Case Plus lc open left](case-plus-lc-open-left.md)
- [Case Plus lc open right](case-plus-lc-open-right.md)

## Typing

- [Typing](typing.md)
- [Perm](perm-2.md)
- [Lc](lc-2.md)
- [Var iff](var-iff.md)
- [Unit iff](unit-iff.md)
- [Abs iff](abs-iff.md)
- [App iff](app-iff.md)
- [Pair iff](pair-iff.md)
- [Case Pair iff](case-pair-iff.md)
- [Case Unit iff](case-unit-iff.md)
- [Lpair iff](lpair-iff.md)
- [Proj₁ iff](proj-iff.md)
- [Proj₂ iff](proj-iff-2.md)
- [Inl iff](inl-iff.md)
- [Inr iff](inr-iff.md)
- [Case Plus iff](case-plus-iff.md)
- [Lunit iff](lunit-iff.md)
- [Case Zero iff](case-zero-iff.md)
- [Wf](wf-2.md)
- [Fv subset dom](fv-subset-dom.md)
- [Dom subset fv](dom-subset-fv.md)
- [App fv disjoint](app-fv-disjoint.md)
- [Pair fv disjoint](pair-fv-disjoint.md)
- [Case Pair fv disjoint](case-pair-fv-disjoint.md)
- [Case Unit fv disjoint](case-unit-fv-disjoint.md)
- [Case Plus fv disjoint](case-plus-fv-disjoint.md)
- [Lpair fv eq](lpair-fv-eq.md)
- [Case Plus fv eq](case-plus-fv-eq.md)
- [Occ eq one](occ-eq-one.md)
- [Occ eq zero](occ-eq-zero.md)
- [Linear substitution](subst-2.md)
- [Open subst](open-subst.md)
- [Open₂ subst](open-subst-2.md)

## Linear λ-calculus: call-by-value safety and an affine variant

- [Values of the call-by-value linear λ-calculus](value.md)
- [Call-by-value reduction of the linear λ-calculus](step.md)
- [Values do not step](not-step.md)
- [Preservation](preservation.md)
- [Progress](progress.md)
- [Type safety: closed typed terms reach only values or reducible terms](value-or-step-of-refl-trans-gen.md)
- [Type safety: closed typed terms never get stuck](not-stuck-of-refl-trans-gen.md)
- [Affine typing](affine-typing.md)
- [Linear terms are affine](affine.md)

## Sources

- F. Pfenning, *Lecture Notes on Linear Functional Programming*, 15-814 Types and Programming Languages, Carnegie Mellon University, Fall 2025, Lecture 19, §§2–4 (not read; unverified).
- P. Wadler, [*A taste of linear logic*](https://homepages.inf.ed.ac.uk/wadler/papers/lineartaste/lineartaste-revised.pdf), author's June 2014 revision, §5, Figure 7 (PDF p. 22), for context splitting in application and tensor rules and context sharing in additive pairs and sum branches. Original edition: *MFCS 1993*, LNCS 711, Springer, 1993 (not read; unverified).

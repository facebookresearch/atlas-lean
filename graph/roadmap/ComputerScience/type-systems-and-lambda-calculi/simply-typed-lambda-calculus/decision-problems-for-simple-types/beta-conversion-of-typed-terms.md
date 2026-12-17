# β-conversion of typed terms

Two [intrinsically typed terms](../tm.md) $t$ and $u$ of the same type $A$ in the same context $\Gamma$ are $\beta$-convertible, written $t =_\beta u$, when they are related by the least equivalence relation on the terms of type $A$ in context $\Gamma$ that contains [full beta reduction](../../strong-normalization-of-full-beta-reduction-in-t/full-beta.md) $\to_\beta$. That is, $=_\beta$ is the smallest relation closed under four rules: $t \to_\beta t'$ implies $t =_\beta t'$; $t =_\beta t'$ and $t' =_\beta t''$ imply $t =_\beta t''$; $t =_\beta t$; and $t =_\beta t'$ implies $t' =_\beta t$.

## Depends on

- [Intrinsically typed terms of the simply typed lambda calculus](../tm.md)
- [Full beta reduction on intrinsically typed terms](../../strong-normalization-of-full-beta-reduction-in-t/full-beta.md)

## Sources

- M. H. B. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*, lecture notes, University of Copenhagen, May 1998: Section 3.2, Definition 3.2.6(ii), p. 47 (β-equality of simply typed terms à la Church as the transitive-reflexive-symmetric closure of β-reduction), and Section 1.2, Definition 1.2.2(ii), p. 6 (the closure rules).

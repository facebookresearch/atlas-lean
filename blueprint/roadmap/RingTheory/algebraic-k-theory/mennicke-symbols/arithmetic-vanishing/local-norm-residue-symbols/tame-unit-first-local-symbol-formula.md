# Tame evaluation with a unit first argument

Let $K$ have finite residue field $k$ of $q$ elements and let $m\ge1$ with $\mu_m\subseteq K$ and residue characteristic prime to $m$. For an integral unit $u$ and $b\in K^\times$, the reduction of $(u,b)_{K,m}$ is $\bar u^{((q-1)/m)\operatorname{ord}_K(b)}$.

## Proof sketch

Choose an $m$-th root $\alpha$ of $u$ in a finite unramified extension. Units act trivially there, while a uniformizer acts as arithmetic Frobenius. Its action on the residue root is $\bar\alpha\mapsto\bar\alpha^q$, so the ratio is $\bar u^{(q-1)/m}$. Decomposing $b$ into a uniformizer power and a unit gives the formula. Reduction is injective on $\mu_m$; in particular $m\mid q-1$ and the formula determines the symbol itself.

## Depends on

- [The Kummer form of the local norm-residue symbol](bms-local-norm-residue-symbol.md)

## Proof depends on

- [Local class field theory: the local Artin map](../../../../../NumberTheory/p-adic-numbers/local-class-field-theory.md)
- [Prime-to-residue-characteristic unit radicals occur in unramified extensions](../field-and-norm-inputs/unit-radicals-in-unramified-extensions.md)
- [Prime-to-residue-characteristic roots of unity reduce injectively](../field-and-norm-inputs/tame-roots-of-unity-reduce-injectively.md)
- [The local norm-residue symbol is bimultiplicative](local-symbol-bimultiplicativity.md)

## Sources

- H. Bass, J. Milnor and J.-P. Serre, Solution of the congruence subgroup problem for SL_n (n≥3) and Sp_2n (n≥2), Publications Mathématiques de l’IHÉS 33 (1967),59–137 — [checked source](https://www.numdam.org/item/PMIHES_1967__33__59_0.pdf), (A.16), exact unit-first-argument formula, printed p.86; arithmetic Frobenius convention retained.

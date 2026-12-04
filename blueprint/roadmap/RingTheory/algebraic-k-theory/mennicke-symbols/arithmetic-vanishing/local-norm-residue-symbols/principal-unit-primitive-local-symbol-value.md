# A principal unit admits a primitive local-symbol value on units

Let $K/\mathbb Q_p$ be finite and contain $\mu_{p^n}$ with $n\ge1$. For every uniformizer $\pi$, there is an integral unit $v$ such that $(1+\pi,v)_{K,p^n}$ has order $p^n$.

## Proof sketch

Use the cyclic extension $E=K(\beta)$ above and choose a generator $\sigma$ of its Galois group. Local reciprocity gives $b\in K^\times$ whose action on $E$ is $\sigma$. Put $d=\operatorname{ord}_K(b)$ and $v=b/\operatorname{Nm}(\beta)^d$. The norm has valuation1, so $v$ is a unit. Removing a norm power does not change the Artin action on $E$. For $\alpha=1+\beta$, the quotient $\sigma(\alpha)/\alpha$ has order $p^n$: a smaller order would make a smaller power of $\sigma$ fix the generating root. This quotient is the desired symbol value.

## Depends on

- [The Kummer form of the local norm-residue symbol](bms-local-norm-residue-symbol.md)

## Proof depends on

- [The shifted Kummer extension has degree m and a uniformizer norm](../polynomial-and-principal-unit-inputs/shifted-kummer-extension-degree-and-norm.md)
- [A finite Galois automorphism group has the extension degree](../polynomial-and-principal-unit-inputs/finite-galois-automorphism-cardinality.md)
- [Local class field theory: the local Artin map](../../../../../NumberTheory/p-adic-numbers/local-class-field-theory.md)

## Sources

- H. Bass, J. Milnor and J.-P. Serre, Solution of the congruence subgroup problem for SL_n (n≥3) and Sp_2n (n≥2), Publications Mathématiques de l’IHÉS 33(1967),59–137 — [checked source](https://www.numdam.org/item/PMIHES_1967__33__59_0.pdf), (A.17), h=1, printed pp.86–87, settles the full image on principal-unit/unit pairs; the uniformizer-specific Eisenstein proof is displayed.

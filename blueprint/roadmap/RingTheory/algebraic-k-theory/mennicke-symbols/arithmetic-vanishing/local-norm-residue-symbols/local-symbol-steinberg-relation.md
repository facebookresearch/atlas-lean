# The local norm-residue symbol satisfies the Steinberg relation

For $a\in K^\times$ with $a\ne1$, one has $(a,1-a)_{K,m}=1$.

## Proof sketch

Let $E=K(\alpha)$ with $\alpha^m=a$. Its Galois group acts on $\alpha$ through a subgroup $H\subseteq\mu_m(K)$. Products of conjugates show that the product of the norms of $1-\zeta\alpha$, for representatives $\zeta$ of $\mu_m/H$, is $\prod_{\zeta\in\mu_m}(1-\zeta\alpha)=1-a$. All factors are nonzero because $a\ne1$. Hence $1-a$ is a norm from $E$, and the norm criterion applies.

## Depends on

- [The Kummer form of the local norm-residue symbol](bms-local-norm-residue-symbol.md)

## Proof depends on

- [The local norm-residue symbol detects a radical norm group](local-symbol-norm-criterion.md)
- [A finite Galois norm is the product over automorphisms](../field-and-norm-inputs/galois-norm-product.md)
- [A radical extension with the roots of unity is cyclic](../field-and-norm-inputs/radical-extension-with-roots-of-unity-is-cyclic.md)

## Sources

- H. Bass, J. Milnor and J.-P. Serre, Solution of the congruence subgroup problem for SL_n (n≥3) and Sp_2n (n≥2), Publications Mathématiques de l’IHÉS 33 (1967),59–137 — [checked source](https://www.numdam.org/item/PMIHES_1967__33__59_0.pdf), (A.13), Steinberg relation, printed p.85; the displayed norm proof makes the nonzero/nonunit-at1 guard explicit.

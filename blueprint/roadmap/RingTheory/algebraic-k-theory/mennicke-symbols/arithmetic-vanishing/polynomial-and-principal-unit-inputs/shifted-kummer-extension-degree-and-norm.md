# The shifted Kummer extension has degree m and a uniformizer norm

Let $K$ be a finite extension of $\mathbb Q_p$ containing $\mu_m$ with $m=p^n,n\ge1$, and let $\pi$ be a uniformizer. Choose $\beta$ in a separable closure with $(\beta+1)^m=1+\pi$. Then $E=K(\beta)$ is cyclic of degree $m$ and $\operatorname{Nm}_{E/K}(\beta)=(-1)^{m+1}\pi$.

## Proof sketch

The shifted polynomial is monic irreducible, hence the minimal polynomial of $\beta$. The simple-extension power basis has dimension $m$, and the generator-minimal-polynomial equality makes its constant term $-\pi$. The power-basis norm formula gives the stated norm. Set $\alpha=\beta+1$; the fields $K(\alpha)$ and $K(\beta)$ agree. The radical-extension theorem makes this extension cyclic because $\mu_m\subseteq K$.

## Depends on

- [Field](../../../../../Algebra/rings-and-fields/field.md)

## Proof depends on

- [A shifted prime-power unit polynomial is Eisenstein](shifted-prime-power-unit-polynomial-irreducible.md)
- [An irreducible monic root polynomial is the minimal polynomial](irreducible-monic-root-minimal-polynomial.md)
- [Power basis of an algebraic simple field extension](algebraic-simple-extension-power-basis.md)
- [The simple-extension generator has the original minimal polynomial](simple-extension-generator-minimal-polynomial.md)
- [Norm of a power-basis generator from its minimal polynomial](power-basis-generator-norm.md)
- [A radical extension with the roots of unity is cyclic](../field-and-norm-inputs/radical-extension-with-roots-of-unity-is-cyclic.md)

## Sources

- H. Bass, J. Milnor and J.-P. Serre, Solution of the congruence subgroup problem for SL_n (n≥3) and Sp_2n (n≥2), Publications Mathématiques de l’IHÉS 33(1967),59–137 — [checked source](https://www.numdam.org/item/PMIHES_1967__33__59_0.pdf), Explicit degree/norm proof of the principal-unit construction used for(A.17) at h=1, printed pp.86–87.

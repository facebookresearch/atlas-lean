# Stokes' formula for infinitesimal rectangles defines the coboundary

Let $\mathcal E$ be a cartesian closed category with finite limits, $R$ a commutative ring object
satisfying the Kock–Lawvere axiom, $M$ an object, and $V$ an $R$-module satisfying the vector form of
the Kock–Lawvere axiom.

1. A map $\Phi:M^{D^n}\times D^n\to V$ is of the form
   $\Phi(\gamma,d)=\int_{\langle\gamma,d\rangle}\omega=d_1\cdots d_n\cdot\omega(\gamma)$ for a unique
   $V$-valued $n$-form $\omega$ on microcubes if and only if, for all $i$, $\lambda\in R$ and
   permutations $\sigma$: (i) $\Phi(\lambda_i\gamma,d)=\lambda\cdot\Phi(\gamma,d)$; (ii)
   $\Phi(\gamma,\lambda_id)=\lambda\cdot\Phi(\gamma,d)$, where $\lambda_i$ multiplies the $i$th
   coordinate by $\lambda$; and (iii) $\Phi(\gamma\circ D^\sigma,d)=\mathrm{sign}(\sigma)\cdot\Phi(\gamma,d)$.
2. For every $V$-valued $(n-1)$-form $\theta$ there is a unique $n$-form $d\theta$ such that
   $\int_{\partial\langle\gamma,d\rangle}\theta=\int_{\langle\gamma,d\rangle}d\theta$ for every infinitesimal
   singular $n$-rectangle $\langle\gamma,d\rangle$.

## Depends on

- [Currents and infinitesimal rectangles](infinitesimal-current.md)
- [Differential forms on microcubes](../classical-differential-forms/microcube-forms.md)
- [Modules satisfying the vector form of the Kock–Lawvere axiom](../../kock-lawvere-axiom/modules-satisfying-the-kock-lawvere-axiom/kock-lawvere-axiom-for-modules.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.14, Proposition 14.4 and its proof, and Theorem 14.5. [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).

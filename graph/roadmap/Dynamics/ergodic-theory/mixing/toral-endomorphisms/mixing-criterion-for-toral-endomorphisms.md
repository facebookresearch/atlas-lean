# Mixing criterion for toral endomorphisms

Let $N\ge1$ and let $M$ be an $N\times N$ integer matrix with $\det M\ne0$, acting on $\mathbb T^N=\mathbb R^N/\mathbb Z^N$ by $f_M(x+\mathbb Z^N)=Mx+\mathbb Z^N$, which preserves the Haar probability measure $\lambda$ ([Haar measure and fibres of a toral endomorphism](haar-measure-and-fibres-of-a-toral-endomorphism.md)). The following are equivalent:

1. $f_M$ is [strongly mixing](../is-mixing.md) for $\lambda$;
2. $f_M$ is ergodic for $\lambda$: every Borel set $A$ with $f_M^{-1}(A)=A$ has $\lambda(A)\in\{0,1\}$;
3. no eigenvalue of $M$ is a root of unity, that is, $\det(M^n-I)\ne0$ for every integer $n\ge1$.

## Depends on

- [Haar measure and fibres of a toral endomorphism](haar-measure-and-fibres-of-a-toral-endomorphism.md)
- [Strong mixing](../is-mixing.md)

## Proof depends on

- [Mixing implies ergodicity](../ergodic.md)
- [Correlation convergence on dense tests implies strong mixing](../correlation-transfer/dense-tests-imply-mixing.md)
- [Stone–Weierstrass](../../../../Topology/function-spaces/stone-weierstrass-star-subalgebra.md)

## Sources

- Y. Benoist and F. Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf), §6.2, Proposition 6.3 and its proof, pp. 46–47.

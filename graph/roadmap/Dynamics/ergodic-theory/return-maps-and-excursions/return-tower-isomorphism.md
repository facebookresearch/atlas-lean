# Conjugacy with the first-return tower

Let $(X,\mathcal B,\mu,T)$ be an invertible, bimeasurable, ergodic, probability-preserving system, and let $A\in\mathcal B$ satisfy $\mu(A)>0$. Let $r:A\to\{1,2,\ldots\}\cup\{\infty\}$ be its [first positive return time](return-clock-and-section-law.md), and assume $\mu(\{a\in A:r(a)=\infty\})=0$. Let $(A,\mathcal B_A,P_A,I)$ be its [induced probability system](return-clock-and-section-law.md). Set $\mathbb N=\{0,1,\ldots\}$ and

$$
A_r=\{(a,j)\in A\times\mathbb N:j<r(a)\},
$$

with the trace of the product $\sigma$-algebra, and define

$$
I_r(a,j)=
\begin{cases}
(a,j+1),&j+1<r(a),\\
(Ia,0),&\text{otherwise}.
\end{cases}
$$

With the invariant probability $Q_r$ [given by the invariant-probability theorem](kakutani-tower-probability.md), the map $\Phi:A_r\to X$ defined by $\Phi(a,j)=T^ja$ is an [isomorphism of probability systems modulo null sets](../kolmogorov-sinai-entropy/is-isomorphic-mod0.md) from $(A_r,Q_r,I_r)$ to $(X,\mu,T)$.

## Expansion

- Prove that $\mu$-almost every full $T$-orbit visits $A$ infinitely often in both time directions (not covered in Paulin, 2026–27, correction of Exercise E.18(4), p. 77).
- Prove that $r$ is integrable for $P_A$ (not covered in Paulin, 2026–27, correction of Exercise E.18(4), p. 77).
- Define $E_k=\{a\in A:r(a)=k\}$ and $F_{k,j}=T^jE_k$ for finite $k\ge1$ and $0\le j<k$ (Paulin, 2026–27, correction of Exercise E.18(4), p. 77).
- Prove that the sets $F_{k,j}$ are pairwise disjoint (stated without proof in Paulin, 2026–27, correction of Exercise E.18(4), p. 77).
- Prove that $\bigcup_{k\ge1}\bigcup_{0\le j<k}F_{k,j}$ is $\mu$-conull in $X$ (stated without proof in Paulin, 2026–27, correction of Exercise E.18(4), p. 77).
- Prove that $T:F_{k,j}\to F_{k,j+1}$ is a measure-preserving bijection for finite $k\ge1$ and $0\le j<k-1$ (stated without proof in Paulin, 2026–27, correction of Exercise E.18(4), p. 77).
- Define $H(x)=(T^{-j}x,j)$ for $x\in F_{k,j}$ on $U=\bigcup_{k\ge1}\bigcup_{0\le j<k}F_{k,j}$ (Paulin, 2026–27, correction of Exercise E.18(4), p. 77).
- Prove that $\Phi^{-1}(B)=\bigcup_{j\in\mathbb N}((A\cap(T^j)^{-1}B\cap\{r>j\})\times\{j\})$ for every measurable $B\subseteq X$ (not covered in Paulin, 2026–27, correction of Exercise E.18(4), p. 77).
- Prove that each set in this union is measurable in $A_r$ (not covered in Paulin, 2026–27, correction of Exercise E.18(4), p. 77).
- Prove that $H:U\to A_r$ is measurable (stated without proof in Paulin, 2026–27, correction of Exercise E.18(4), p. 77).
- Prove that $H_*(\mu|_U)=Q_r$ (stated without proof in Paulin, 2026–27, correction of Exercise E.18(4), p. 77).
- Prove that $H(Tx)=I_r(Hx)$ for $\mu$-almost every $x$ (stated without proof in Paulin, 2026–27, correction of Exercise E.18(4), p. 77).
- Prove that $H(\Phi(a,j))=(a,j)$ for $Q_r$-almost every $(a,j)$ (stated without proof in Paulin, 2026–27, correction of Exercise E.18(4), p. 77).
- Prove that $\Phi(H(x))=x$ for $\mu$-almost every $x$ (stated without proof in Paulin, 2026–27, correction of Exercise E.18(4), p. 77).

## Depends on

- [First-return map, invariant section law and sweep](return-clock-and-section-law.md)
- [The invariant probability of a Kakutani tower](kakutani-tower-probability.md)
- [Isomorphism of systems modulo null sets](../kolmogorov-sinai-entropy/is-isomorphic-mod0.md)

## Proof depends on

- [First-return map, invariant section law and sweep](return-clock-and-section-law.md)
- [Measurability of the Kakutani transformation](kakutani-transformation-measurable.md)
- [The invariant probability of a Kakutani tower](kakutani-tower-probability.md)

## Sources

Frédéric Paulin, *Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*, M2 course notes, preliminary 2026–27 version, [course notes](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf): Exercise E.18(4), p. 69; correction of Exercise E.18(4), p. 77.

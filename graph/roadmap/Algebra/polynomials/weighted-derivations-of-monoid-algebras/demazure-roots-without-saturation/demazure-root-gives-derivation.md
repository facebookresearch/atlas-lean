# A Demazure root gives a homogeneous locally nilpotent derivation

Let $k$ be an algebraically closed field of characteristic zero, let $S$ be a finitely generated additive submonoid of a finite-rank free abelian group, and let $M=S-S$ be its group completion. The algebra $k[S]$ has basis $\chi^m$ for $m\in S$, multiplication $\chi^m\chi^{m'}=\chi^{m+m'}$, and unit $\chi^0$. Give it the $M$-grading in which $\chi^m$ has degree $m$ and the components outside $S$ are zero.

Let $S^*=\{u\in\operatorname{Hom}(M,\mathbb Z):u(m)\ge 0\text{ for all }m\in S\}$. A face is a submonoid that contains both summands whenever it contains their sum. A ray is a face isomorphic to the additive monoid $\mathbb Z_{\ge 0}$, and its generator is called primitive. Let $\rho$ be the primitive generator of a ray of $S^*$. A degree $\alpha\in M$ is a Demazure root with that distinguished ray if $\rho(\alpha)=-1$ and $m+\alpha\in S$ for every $m\in S$ with $\rho(m)>0$.

For such a root, the $k$-linear map determined by

$$
D_{\alpha,\rho}(\chi^m)=\begin{cases}
\rho(m)\chi^{m+\alpha}, & \rho(m)>0,\\
0, & \rho(m)=0
\end{cases}\qquad(m\in S)
$$

is a nonzero $k$-derivation, meaning it satisfies the Leibniz rule. The integer coefficient is interpreted in $k$. This map is homogeneous of degree $\alpha$, meaning that it shifts every graded component by $\alpha$, and locally nilpotent, meaning that each element is killed by some positive iterate. In fact, $D_{\alpha,\rho}^{\rho(m)+1}(\chi^m)=0$ for every $m\in S$.

## Depends on

- [Cancellation criterion](../../../categories-of-algebraic-structures/groups-and-monoids/calculations-in-grothendieck-additive-groups/of-injective-iff-is-cancel-add.md)
- [Difference of generators](../../../categories-of-algebraic-structures/groups-and-monoids/calculations-in-grothendieck-additive-groups/exists-eq-of-sub-of.md)

## Proof depends on

None.

## Sources

- Roberto Díaz and Alvaro Liendo, "On the automorphism group of non-necessarily normal affine toric varieties", Int. Math. Res. Not. IMRN 2024, no. 2, 1624–1649, doi:10.1093/imrn/rnad050; arXiv:2208.11755v2, Definition 3.1 (p. 10) and Lemma 3.9 with the preceding construction (p. 12).

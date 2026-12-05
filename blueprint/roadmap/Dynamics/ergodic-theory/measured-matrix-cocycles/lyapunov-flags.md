# Which vectors grow at which rates?

Suppose $T$ preserves a probability on $X$, $d\ge1$, and $M:X\to GL_d(\mathbb R)$ is measurable. Assume **both** $\log^+\|M\|$ and $\log^+\|M^{-1}\|$ are integrable. For the left products $P_n$, there is one conull set on which the forward growth law holds for every nonzero vector. The inverse-matrix hypothesis controls contraction; it does not give an inverse for the base map.

## Expansion

- The forward Oseledets filtration is a measurable decreasing flag $\mathbb R^d=V_1(x)\supsetneq\cdots\supsetneq V_{s+1}(x)=0$ with finite rates $\lambda_1(x)>\cdots>\lambda_s(x)$. A nonzero $v$ satisfies $n^{-1}\log\|P_n(x)v\|=\lambda_i(x)+o(1)$ on the layer $V_i(x)\setminus V_{i+1}(x)$; equivalently the vectors of rate at most $\lambda_i$ together with zero determine $V_i$. This characterises the flag uniquely a.e.
- Each step satisfies $M(x)V_i(x)=V_i(Tx)$. The rates and their multiplicities $m_i=\dim V_i-\dim V_{i+1}$ are invariant and thus constant a.e. under ergodicity; the subspaces themselves can still vary.
- With the Euclidean norm, $\|\bigwedge^j P_n\|$ is the product of the $j$ largest singular values. Consecutive differences of its normalised log limits give the limits of $n^{-1}\log\sigma_j(P_n)$, namely the rates in decreasing order repeated $m_i$ times. These logarithmic rates need not be nonnegative.
- The positive operators $(P_n^{\mathsf T}P_n)^{1/(2n)}$ converge a.e. to a positive definite operator. Its eigenvalues are $e^{\lambda_i}$; the sum of eigenspaces for eigenvalues at most $e^{\lambda_i}$ is $V_i$. Its orthogonal eigenspaces need not be carried to one another by $M$.
- The determinant gives $\sum_i m_i\lambda_i=\lim_n n^{-1}\log|\det P_n|=\mathbb E[\log|\det M|\mid\mathcal I_T]$ a.e. Here $\mathcal I_T$ is the invariant $\sigma$-algebra; the two moment bounds control the two signs of $\log|\det M|$. Multiplying $M$ by $|\det M|^{-1/d}$ subtracts $1/d$ of this mean from every rate without changing the flag.
- In dimension two with $|\det M|=1$, write the rates with repetition as $\chi,-\chi$. If $\chi=0$ the two extreme singular values squeeze every vector rate to zero. Where $\chi>0$, successive least-stretched right singular lines have angles with exponentially decaying sine: it is bounded by $\|M(T^n x)\|/(\|P_n\|\|P_{n+1}\|)$. Their limit is the unique line of rate $-\chi$; every vector outside it has rate $\chi$.
- If the base is also invertible with measurable inverse (modulo null sets), put $P_{-n}(x)=P_n(T^{-n}x)^{-1}$ for $n>0$. Intersecting the forward and backward flags yields measurable equivariant summands $E_i$ with $V_i=\bigoplus_{j\ge i}E_j$. On $E_i\setminus\{0\}$ the limit of $(1/n)\log\|P_n v\|$ in **both** signed time directions is $\lambda_i$; dividing the backward logarithm by $|n|$ instead gives $-\lambda_i$.

## Why the fast line may need a history

On the one-sided fair binary shift, write $Tx=(x_1,x_2,\ldots)$ and take the matrix with rows $(2,0)$ and $(x_0,1/2)$. Both possible matrices and their inverses are bounded. The vertical line has rate $-\log 2$. Every other vector has rate $\log 2$: its first coordinate doubles at each step and its slope changes by $s\mapsto x_0/2+s/4$, remaining bounded along the forward orbit.

A measurable equivariant line complementary to the vertical would therefore have a finite slope satisfying $s(Tx)=x_0/2+s(x)/4$ almost everywhere. After $n$ steps the slope lies in $[0,2/3]+4^{-n}s(x)$. Since $s(T^nx)$ has the same law as $s(x)$, this forces $0\le s\le 2/3$ almost surely; no moment bound on the proposed slope is needed. Now $s(Tx)\le 1/6$ when $x_0=0$, whereas $s(Tx)\ge 1/2$ when $x_0=1$. The tail would determine the independent first bit. Thus no such line exists on the one-sided base.

On the two-sided shift the slope $s(x)=\tfrac12\sum_{j\ge1}4^{-(j-1)}x_{-j}$ does satisfy the equation. It uses the past coordinates discarded by the one-sided shift. Having the fast forward rate is not the same as choosing the fast direction equivariantly.

## Depends on

- [Norm growth of measured products](norm-growth.md)
- [Real singular value decomposition](../../../LinearAlgebra/matrix-decompositions/singular-value-decomposition/singular-value-decomposition-theorem/real-singular-value-decomposition.md)

## Proof depends on

- [Birkhoff averages over the invariant sigma-algebra](../birkhoff-ergodic-theorem/tendsto-birkhoff-average-cond-exp-ae.md)
- [An integrable observable at the endpoint is sublinear](../kingman-s-subadditive-ergodic-theorem/tendsto-comp-div-at-top.md)

## Sources

- F. Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), preliminary 2026–27 course, §2.4, Theorem 2.13 and remarks, pp. 57–59; determinant reduction and planar forward proof, pp. 60–65.
- S. Filip, [*Notes on the Multiplicative Ergodic Theorem*](https://arxiv.org/abs/1710.10694), §§2.2.6–2.2.10, pp. 6–7, for multiplicities and the intersection of forward and backward filtrations in the ergodic case.

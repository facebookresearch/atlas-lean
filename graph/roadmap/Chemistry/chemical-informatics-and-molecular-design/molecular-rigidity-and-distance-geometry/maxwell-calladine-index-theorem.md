# Maxwell-Calladine Index Theorem for Frameworks

For a bar-joint framework in $\mathbb{R}^d$ whose joints affinely span the space, Maxwell's count $dj-b-\binom{d+1}{2}$ equals the number of independent internal mechanisms minus the number of independent self-stresses.

Let $d\ge 1$, let $G=(V,E)$ be a finite simple graph with $j=|V|$ joints and $b=|E|$ bars, and let $p:V\to\mathbb{R}^d$ be a placement whose image affinely spans $\mathbb{R}^d$, so $j\ge d+1$. The rigidity matrix $R(p)$ is the $b\times dj$ real matrix whose row for the bar $uv$ carries $p(u)-p(v)$ in the $d$ columns of $u$, $p(v)-p(u)$ in the columns of $v$, and zeros elsewhere. An infinitesimal motion is a vector $q\in\ker R(p)\subseteq(\mathbb{R}^d)^V$, that is, $(p(u)-p(v))\cdot(q(u)-q(v))=0$ for all $uv\in E$. The trivial motions $q(v)=Ap(v)+t$, with $A$ a real skew-symmetric $d\times d$ matrix and $t\in\mathbb{R}^d$, form a subspace $T(p)\subseteq\ker R(p)$ of dimension $\binom{d+1}{2}$, the dimension count using that $p(V)$ affinely spans $\mathbb{R}^d$. A self-stress is a vector $\omega\in\mathbb{R}^E$ with $\omega^{\mathsf{T}}R(p)=0$, that is, $\sum_{v:\,uv\in E}\omega_{uv}(p(u)-p(v))=0$ for every $u\in V$. Define the number of internal mechanisms $m$ and of independent self-stresses $s$ by

$$
m=\dim\ker R(p)-\binom{d+1}{2},\qquad s=\dim\ker R(p)^{\mathsf{T}} .
$$

**Theorem.** With these definitions,

$$
dj-b-\binom{d+1}{2}=m-s .
$$

In particular the framework is isostatic (infinitesimally rigid with $m=0$ and stress-free with $s=0$) only if $b=dj-\binom{d+1}{2}$, and $b<dj-\binom{d+1}{2}$ forces $m>0$.

## Context

Maxwell's 1864 rule for stiff frames counts bars against joint freedoms; Calladine's index theorem makes it exact by accounting for states of self-stress. The same bookkeeping drives constraint counting for network glasses and the analysis of isostatic structures.

## Depends on

None.

## Proof depends on

None.

## Expansion

Apply rank-nullity to $R(p)$ and to its transpose: $dj=\operatorname{rank}R(p)+\dim\ker R(p)$ and $b=\operatorname{rank}R(p)+\dim\ker R(p)^{\mathsf{T}}$; subtracting and substituting $\dim\ker R(p)=m+\binom{d+1}{2}$ gives the identity. Needed sub-lemmas: trivial motions lie in the kernel because $(p(u)-p(v))\cdot A(p(u)-p(v))=0$ for skew-symmetric $A$; the map $(A,t)\mapsto q$ is injective when $p(V)$ affinely spans $\mathbb{R}^d$, so $\dim T(p)=\binom{d+1}{2}$; and the left kernel of $R(p)$ is exactly the space of equilibrium stresses, by expanding $\omega^{\mathsf{T}}R(p)$ joint by joint. Rank-nullity for finite-dimensional real matrices completes the argument.

## Sources

- [C. R. Calladine, Buckminster Fuller's tensegrity structures and Clerk Maxwell's rules for the construction of stiff frames, International Journal of Solids and Structures 14 (1978) 161-172](https://doi.org/10.1016/0020-7683%2878%2990052-5)

# Gillet–Soulé estimate under dilation

Let $K$ be a [convex](../../../Geometry/convex-geometry/convex-set.md) centrally symmetric bounded and absorbing set in
$\mathbb{R}^n$, with polar body

$$
K^\ast=\{x\in\mathbb{R}^n:|\langle x,y\rangle|\le 1
\text{ for all }y\in K\},
$$

where $\langle\cdot,\cdot\rangle$ is the usual pairing. Write $V(K)$ and
$V(K^\ast)$ for their volumes, and put $M(K)=\#(K\cap\mathbb{Z}^n)$.
Suppose $f(n)>0$ is a constant depending only on $n$ such that
$V(K)V(K^\ast)\ge f(n)$. For every real number $a>1$, writing
$aK=\{ay:y\in K\}$ and $M(aK)=\#(aK\cap\mathbb{Z}^n)$, one has

$$
M(K)\le M(aK)\le\frac{a^nM(K)36^n}{f(n)}.
$$

## Depends on

- [Convex set](../../../Geometry/convex-geometry/convex-set.md)

## Proof depends on

None.

## Expansion

- Prove that $\#(K^\ast\cap\mathbb{Z}^n)V(K)\le 6^nM(K)$ for a convex centrally symmetric bounded and absorbing set $K\subset\mathbb{R}^n$ (used without proof in Moriwaki, 2009, proof of Proposition 2.1, inequality (2.1.2), citing H. Gillet and C. Soulé, *On the number of lattice points in convex symmetric bodies and their duals*, 1991)
- Prove that $M(aK)V((aK)^\ast)\le 6^n\#((aK)^\ast\cap\mathbb{Z}^n)$ for $a>1$, where $(aK)^\ast=\{x\in\mathbb{R}^n:|\langle x,z\rangle|\le 1\text{ for all }z\in aK\}$ and $V((aK)^\ast)$ is its volume (used without proof in Moriwaki, 2009, proof of Proposition 2.1, inequality (2.1.2), citing H. Gillet and C. Soulé, *On the number of lattice points in convex symmetric bodies and their duals*, 1991)

## Sources

A. Moriwaki, Continuity of volumes on arithmetic varieties, J. Algebraic Geom. 18, 407–457, 2009, [arXiv:math/0612269v2](https://arxiv.org/abs/math/0612269v2): §2, proof of Proposition 2.1, inequalities (2.1.2) and (2.1.3), arXiv pp. 13–14.

H. Gillet and C. Soulé, On the number of lattice points in convex symmetric bodies and their duals, Israel J. Math. 74, 347–357, 1991, [published paper](https://doi.org/10.1007/BF02775796): Theorem 1, as cited in Moriwaki's proof of Proposition 2.1.

H. Gillet and C. Soulé, On the number of lattice points in convex symmetric bodies and their duals, Israel J. Math. 74, 347–357, 1991, [published paper](https://doi.org/10.1007/BF02775796): Proposition 4, as cited in Moriwaki's proof of Proposition 2.1.
